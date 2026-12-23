-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad (foldM)
import Control.Monad.Except (MonadError, throwError)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam name body -> do
    argTy <- fresh
    bodyTy <- fresh
    let bodyEnv = Env (Map.insert name argTy types)
    bodyEqs <- equations bodyEnv body bodyTy
    pure ((expected, argTy :-> bodyTy) : bodyEqs)
  App fun arg -> do
    argTy <- fresh
    funEqs <- equations env fun (argTy :-> expected)
    argEqs <- equations env arg argTy
    pure (funEqs ++ argEqs)
  If cond yes no -> do
    condEqs <- equations env cond TBool
    yesEqs <- equations env yes expected
    noEqs <- equations env no expected
    pure (condEqs ++ yesEqs ++ noEqs)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify x y | x == y = pure mempty
unify (TVar name) ty
  | name `Set.member` freeTVars ty =
      throwError ("Бесконечный тип " <> name <> " = " <> show ty)
  | otherwise = pure (substTyOf [(name, ty)])
unify ty var@(TVar _) = unify var ty
unify (arg1 :-> res1) (arg2 :-> res2) = solve [(arg1, arg2), (res1, res2)]
unify x y = throwError ("Несовместимые типы " <> show x <> " и " <> show y)


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve = foldM step mempty
  where
    step subst (left, right) = do
      new <- unify (appSubstTy subst left) (appSubstTy subst right)
      pure (new <> subst)


-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
  root <- fresh
  eqs <- equations (envOf []) term root
  subst <- solve eqs
  pure (appSubstTy subst root)
