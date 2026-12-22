# 단일 차수 최소해는 어디로 수렴하나

**실수 밑을 하나 고정할 때, Lean이 밑의 조건만으로 확인한 두 구간이 있다.** $`1<a\le e^{1/e}`$에서는 첫 실수 고정점 아래의 정규화 해를 얻는다. $`2\le a\le e`$에서는 크네저 해를 얻는다. 두 구간 모두 속도와 복원한 실수 높이 함수의 수렴이 고정한 모든 미분 차수에서 성립한다. 그 밖의 밑은 [수기 증명과 구간 검산의 범위](WeldingIntervals.md)에 정리했다.

[문제 정의](../TetrationEnergy/Single/Problem.lean) · [구간 정리](../TetrationEnergy/Single/Range/Conclusion.lean) · [더 넓은 범위](WeldingIntervals.md) · [증명 원고](Welding.md) · [공리 검사](../Verify.lean)

## 최소화하는 양

$`L=\log a`$, $`f(x)=e^{Lx}`$로 둔다. $`k\ge1`$에서 $`g\in H^k(0,1)`$의 연속 대표를 쓰고 $`g(0)=1`$로 정규화한다. $`0\le j<k`$마다 $`g(f(x))`$의 0에서 왼쪽 $`j`$차 미분값과 $`f'(x)g(x)`$의 오른쪽 미분값을 맞춘다. $`j=0`$이면 $`g(1)=L`$이다. 최소화하는 양은

```math
E_k(g)=\int_0^1 |g^{(k)}(x)|^2\,dx .
```

[약미분 정의](../TetrationEnergy/Single/Sobolev/SobolevWeak.lean)와 [실제 적분의 일치](../TetrationEnergy/Single/Sobolev/OriginalEnergy.lean), [양 끝의 한쪽 미분 조건](../TetrationEnergy/Single/JuliaOneSided.lean)을 증명했다. 모든 $`L>0`$에서 최소해 $`G_k`$는 $`[0,1]`$ 위에서 유일하고 차수 $`2k-1`$ 이하인 다항식이다. 예를 들어 $`G_1(x)=1+(L-1)x`$이고 $`E_1(G_1)=(L-1)^2`$이다. 내부 계산은 $`n=k-1`$을 쓰며 최종 정리의 $`k`$는 실제 미분 차수다.

## 첫 실수 고정점이 있는 밑

[구간 정리](../TetrationEnergy/Single/RealFixed/Conclusion.lean) `real_fixed_interval`은 $`1<a\le e^{1/e}`$만 입력받는다. $`p=\min\{x:a^x=x\}`$일 때 정규화 조건 $`H(0)=1`$과 $`H(f(x))=f'(x)H(x)`$를 만족하는 $`[0,p]`$ 위 $`C^1`$ 속도 $`H`$는 유일하다. $`H`$는 $`p`$ 아래에서 양수이고 $`H(p)=0`$이다. 복원한 실수 높이 함수는 증가하며 높이가 무한대로 갈 때 $`p`$로 간다.

| 밑 | 고정 미분 차수의 오차 상한 | 예시 |
|---|---|---|
| $`1<a<e^{1/e}`$ | $`Ck(p/q)^k`$, $`p<e<q`$는 두 고정점 | $`\sqrt2`$에서 $`p=2,\ q=4`$ |
| $`a=e^{1/e}`$ | $`C/k`$ | $`p=e`$ 하나로 합쳐짐 |

[기하급수 상한](../TetrationEnergy/Single/RealFixed/Geometric/Conclusion.lean)과 위 구간 정리의 오차는 속도와 아벨 좌표에는 $`[0,1]`$, 역함수에는 $`[-1,0]`$, 테트레이션에는 **높이 $`(-2,\infty)`$ 전체**에서 적용된다. 에너지가 최솟값의 고정 배수 이내인 모든 허용 함수에 같은 상수를 쓴다. 밑과 미분 차수, 배수는 고정한다.

[양의 계수로 바꾼 접합식](General/RealFixed.md)에서 [마지막 열의 크기](../TetrationEnergy/Single/RealFixed/Geometric/Terminal.lean)를 제어한다. [오른쪽의 모든 반복](../TetrationEnergy/Single/RealFixed/ForwardJets.lean)은 고정된 복소 원판에서 유계다. [왼쪽 한 칸](../TetrationEnergy/Single/RealFixed/BackwardJets.lean)에서는 두 로그가 공유하는 항을 빼고 [평균값 공식](../TetrationEnergy/Single/RealFixed/Quotient.lean)을 적용한다. [더 빠른 수기 상한](General/Faster.md)은 따로 증명한다.

밑이 차수마다 바뀌어도 [공통 상한](../TetrationEnergy/Single/RealFixed/Uniform/Conclusion.lean) $`C/k`$가 속도의 고정 차수 미분과 복원한 높이 함수값에 성립한다. [더 빠른 공통 상한](General/UniformBase.md)은 수기 논증이다.

## 증가율의 로그가 볼록할 때

[필요충분조건](../TetrationEnergy/Single/Above/Sharp.lean)은 $`a>1`$일 때 이 실수 조건으로 해가 유일하게 정해지는 범위를 $`a\le e^{1/e}`$로 확정한다. [작은 밑에서 선택된 해와 보간식](General/Selection.md), [큰 밑에서의 비유일성](General/AboveConvex.md)에 증명과 예를 모았다. 볼록성을 이용한 선택과 에너지에 의한 수렴은 서로 구분된다.

## 크네저 해로 가는 밑과 오차

$`2\le a\le e`$에서 $`\alpha(0)=-1,\ \alpha(1)=0`$인 크네저 아벨 함수와 테트레이션 $`T`$를 구성했다. $`T(\alpha(x))=x`$이므로

```math
G_*(x)=\frac{\alpha'(0)}{\alpha'(x)}
      =\frac{T'(\alpha(x))}{T'(-1)} .
```

$`G_k`$는 충분히 큰 $`k`$에서 양수다. 따라서 $`H_k(x)=-1+\frac{\int_0^x \frac{dt}{G_k(t)}}{\int_0^1 \frac{dt}{G_k(t)}}`$의 역함수를 $`[-1,0]`$에서 취하고 $`T_k(h+1)=e^{L T_k(h)}`$로 잇는다. 정수 높이를 가로질러도 $`T_k`$는 $`C^k`$이다. 이 복원은 유한한 차수에서도 원래 속도를 보존한다. [도함수 비율](../TetrationEnergy/Single/Height/PositiveTrial.lean)을 쓰면 $`[0,1]`$의 두 끝을 포함해

```math
G_k(x)=\frac{T_k'(H_k(x))}{T_k'(-1)} .
```

| 대상 | 오차를 재는 범위 | 고정된 $`j\ge0`$에서의 상한 |
|---|---|---|
| $`G_k^{(j)}-G_*^{(j)}`$ | $`[0,1]`$ | $`O_j(k^{-s})`$ |
| $`H_k^{(j)}-\alpha^{(j)}`$ | $`[0,1]`$ | $`O_j(k^{-s})`$ |
| $`(H_k^{-1})^{(j)}-(\alpha^{-1})^{(j)}`$ | $`[-1,0]`$ | $`O_j(k^{-s})`$ |
| $`T_k^{(j)}-T^{(j)}`$ | 임의의 콤팩트 집합 $`K\subset(-2,\infty)`$ | $`O_{j,K}(k^{-s})`$ |

[구간 전체의 지수](../TetrationEnergy/Single/Range/Rate.lean) $`s(a)=2(\nu-1)`$는 밑이 증가할수록 엄격히 작아진다. 따라서 구간 전체에서 $`6.8939014395`$를 보장 지수로 쓸 수 있다. 오차 상수와 시작 차수는 밑에 따라 달라질 수 있다.

[양 끝 지수의 검증 구간](../TetrationEnergy/Single/Rate/ExponentBounds.lean)은 밑 2에서 $`9.1682848695<s<9.1682848728`$, 밑 $`e`$에서 $`6.8939014395<s<6.8939014408`$이다. $`s=2(\nu-1)`$이며 $`\nu`$는 [수렴률 부록](WeldingRate.md)에 정의되어 있다. 최적 지수와 오차 상수의 수치는 미정이다.

**얼마나 정확하게 최소화해야 할까?** [근사 최소해 정리](../TetrationEnergy/Single/NearRecovery.lean)에서 고정된 $`M\ge1`$에 대해 $`E_k(g)\le M E_k(G_k)`$인 모든 허용 함수에 네 행의 상한을 동시에 증명했다. 예를 들어 최솟값의 두 배 이내여도 같은 지수를 보장한다. 미리 정한 $`J`$에 대해 $`0\le j\le J`$ 전체에 같은 상수와 시작 차수를 쓸 수 있다. 둘은 밑, $`M,J,K`$에 따라 달라질 수 있고 개별 $`g`$에는 의존하지 않는다. 최솟값이 0이면 이 비교를 통과한 함수도 최소해다.

[양수인 허용 함수의 복원](../TetrationEnergy/Single/Height/PositiveTrial.lean)은 각 $`k\ge1`$에서 성립한다. 일반 허용 함수의 속도는 $`k-1`$차까지 연속 미분 가능하다. [역함수 미분방정식](../TetrationEnergy/Single/Height/FiniteFlow.lean)과 [이음점의 미분값 일치](../TetrationEnergy/Single/Height/FiniteSeam.lean)로 복원한 높이 함수가 $`k`$차까지 매끄러워진다. 위 에너지 조건은 충분히 큰 차수에서 양수성을 보장한다.

## 복소 고정점을 쓰는 증명

1. [접합 행렬](../TetrationEnergy/Single/Matrix.lean)과 [최소화](../TetrationEnergy/Single/Primal.lean)로 비교 다항식과 최소해를 구한다. [외부 경로](../TetrationEnergy/Single/Contour/ContourCertificate.lean)와 [띠의 푸리에 추정](../TetrationEnergy/Single/Fourier/FourierBridge.lean)을 이용해 두 끝의 테일러 다항식을 함께 제어한다. 중간 차수에 별도의 성장 가정이 없다.
2. [복소 아벨 함수의 존재](../TetrationEnergy/Single/Kneser/KneserExistence.lean)와 [유일성](../TetrationEnergy/Single/KneserUniqueness.lean)을 증명해 [극한을 식별한다](../TetrationEnergy/Single/KneserLimit.lean). 유일성은 [기본 영역](../TetrationEnergy/Single/Orbit/OrbitFundamental.lean)에서의 연속성, 내부 정칙성, 단사성, 아벨 식과 정규화 아래 성립한다. 문헌의 명칭과 영역은 [Trappmann–Kouznetsov의 기준 1](https://arxiv.org/pdf/1006.3981#page=5)과 [정리 5](https://arxiv.org/pdf/1006.3981#page=11)를 참고했다.
3. [오차를 확대해 얻는 극한](../TetrationEnergy/Single/Rate/NoEscape.lean)이 내부나 경계에서 0이 아닌 채로 남을 수 없음을 보인다. 이 방법으로 수렴률 부록 5~6절과 같은 지수를 얻는다. [원래 차수와 임의의 최소해](../TetrationEnergy/Single/ActualRate.lean)에 대한 오차까지 검증했다.
4. [복소 테트레이션](../TetrationEnergy/Single/ComplexKneser.lean)은 $`\mathbb C\setminus(-\infty,-2]`$에서 정칙이고 위 아벨 함수의 역함수라는 조건으로 유일하다. [정규화와 역함수 항등식](../TetrationEnergy/Single/Kneser/TowerLaws.lean)은 실수 단위 구간 전체를 포함한다. [도함수 비교](../TetrationEnergy/Single/Height/TowerJets.lean)는 실수 높이에서 이 함수의 복소 도함수를 쓴다. 복소 높이 전체에 대한 근사해의 수렴은 여기서 다루지 않는다.

## 검증 방법

[구간 정리](../TetrationEnergy/Single/Range/Conclusion.lean) `single_order_interval`은 $`2\le a\le e`$만 입력받는다. [결론 목록](../TetrationEnergy/Single/Conclusion.lean)의 `Results`를 모두 증명한다. [각도의 단조성](../TetrationEnergy/Single/General/CertificateInterval.lean)을 이용해 구간을 정하고 [기울기 하한](../TetrationEnergy/Single/Range/Drift.lean)을 증명한 뒤 [12개의 닫힌 구간](../TetrationEnergy/Single/Range/Rows.lean) 전체에 부등식을 적용한다. 각 구간의 양 끝이 맞닿으므로 사이에 빠지는 밑이 없다. [초기 조건부 정리](../TetrationEnergy/Single/Main.lean)는 중간 단계다. Python 검산표와 외부 문헌을 Lean의 공리로 사용하지 않는다.

프로젝트 폴더에서 `lake build`로 빌드와 공리 검사를 실행한다. `lake env leanchecker --fresh Verify`로 가져온 증명을 커널에서 다시 검사할 수 있다. [재검증 안내](../README.ko.md#재검증)에 실행 순서를 정리했다.
