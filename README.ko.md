# 단일·다중 차수 최소 에너지와 크네저 속도

[English](README.md) · [선행 연구와 3차 예제](docs/RelatedWork.md) · [밑별 탐색기](docs/explorer.html) · Lean 4.32.0 · Mathlib v4.32.0 · [증명 안내](docs/SingleLean.md) · [공리 검사](Verify.lean)

프로젝트 폴더에서 `docs/explorer.html`을 브라우저로 열면 밑에 따라 정리와 검증 범위가 어떻게 달라지는지 볼 수 있다. GitHub에서는 HTML 소스가 표시된다.

**선행 연구와의 관계.** 밑 e의 비교 다항식은 [Paulsen의 유한 줄리아 계](https://doi.org/10.11568/kjm.2016.24.1.81)와 같고, [Unal의 논문과 Lean 프로젝트](https://github.com/enesunal/finite-julia-tetration)가 그 수렴을 다룬다. 여기서는 접합 조건을 만족하는 함수 전체에서 미분 에너지를 최소화한다. 3차 문제에서 비교 다항식의 에너지는 36/121, 최소 에너지는 30/101이다. `python -B checks/cubic.py`로 두 값을 유리수로 검산할 수 있다. 도함수의 로그볼록성도 [2007년의 공개 토론](https://tetrationforum.org/showthread.php?tid=48)에 등장한다. 이 저장소에서 검증한 것은 해의 유일성이 성립하는 밑의 정확한 범위다.

## 단일 차수의 균등수렴

모든 $`a>1,\ k\ge1`$에서 [원래 문제](TetrationEnergy/Single/Problem.lean)의 $`k`$차 미분 제곱적분을 최소화하는 함수는 유일하며 차수 $`2k-1`$ 이하인 다항식이다. 두 구간에서 밑의 조건만으로 수렴을 Lean으로 증명했다.

**실수 고정점이 있는 $`1<a\le e^{1/e}`$** 에서는 [첫 고정점 $`p`$ 아래의 정규화 해](TetrationEnergy/Single/RealFixed/Conclusion.lean)를 얻는다. 복원한 높이 함수와 각 고정 차수 도함수의 오차는 높이 $`(-2,\infty)`$ 전체에서 $`O(1/k)`$이다. 두 고정점 $`p<q`$가 있으면 [강화한 상한](TetrationEnergy/Single/RealFixed/Geometric/Conclusion.lean) $`O(k(p/q)^k)`$이 성립한다. 밑 $`\sqrt2`$에서는 $`O(k/2^k)`$이다. [수기 증명](docs/General/RealFixed.md)과 [더 빠른 상한](docs/General/Faster.md)을 함께 볼 수 있다.

밑을 바꾸어도 [공통 상한](TetrationEnergy/Single/RealFixed/Uniform/Conclusion.lean) $`C/k`$가 속도의 고정 차수 미분과 복원한 높이 함수값에 적용된다. [높이 보간식](docs/General/Selection.md)과 [더 빠른 수기 상한](docs/General/UniformBase.md)을 따로 정리했다.

**$`2\le a\le e`$** 에서는 크네저 속도와 크네저 테트레이션으로 수렴한다.

[구간 정리](TetrationEnergy/Single/Range/Conclusion.lean) `single_order_interval`은 밑의 범위만 가정한다. 속도는 $`[0,1]`$에서, 복원한 테트레이션은 실수 높이 $`(-2,\infty)`$의 각 콤팩트 집합에서 수렴한다. 고정한 모든 차수의 도함수에 대해 밑 2에서 $`O(k^{-9.16828})`$, 밑 $`e`$에서 $`O(k^{-6.89390})`$의 상한이 성립한다. [검증한 지수 구간](TetrationEnergy/Single/Rate/ExponentBounds.lean)에서 안전하게 내린 수치다.

[구간 전체의 오차 상한](TetrationEnergy/Single/Range/Rate.lean)은 $`O_a(k^{-6.8939014395})`$이다. [밑에 따른 증명 범위](docs/WeldingIntervals.md)에 더 넓은 구간에 대한 수기 증명과 구간 산술 검증을 따로 정리했다.

- [증명 원고](docs/Welding.md)와 [기하 부록](docs/WeldingGeometry.md)에서 비교 다항식과 두 끝의 접합 조건으로부터 상한을 얻는다.
- [극한 식별](docs/WeldingLimit.md)과 [복소 테트레이션](TetrationEnergy/Single/ComplexKneser.lean)은 아벨 함수의 정규화와 단사성, 역함수의 정의역과 유일성을 다룬다.
- [수렴률 부록](docs/WeldingRate.md)과 [Lean 검증 범위](docs/SingleLean.md)는 같은 오차 상한을 얻는 두 증명 경로를 설명한다.

[근사 최소해 정리](TetrationEnergy/Single/NearRecovery.lean)는 같은 정규화와 접합 조건 아래 에너지가 최솟값의 고정 배수 이내인 함수에도 위 상한을 보장한다. 충분히 큰 차수에서 양수성, 양방향 역함수 관계와 정수 높이를 포함한 $`C^k`$ 매끄러움이 함께 성립한다.

별도 검산에는 Python과 python-flint 0.9.0을 사용했다. `python -B checks/welding_geometry.py`는 원고의 기하 부등식, `python -B checks/welding_rate.py`는 두 유한 차수 사이의 차이를 검사한다. 후자에 `--extended`를 붙이면 256차도 포함한다. Lean 정리의 증명에는 이 실행 결과가 필요하지 않다.

## 다중 차수의 수렴과 오차 상한

[수렴 증명 원고](docs/Convergence.md)에서 **약 1.88394와 4.81048 사이의 열린 구간**에 속하는 밑을 다룬다. 정확한 양 끝값은 원고 1절에 있다. 밑 2, e, 3이 포함된다. 1차부터 k차까지를 합한 에너지에서 최소해의 균등수렴과 밑별 오차 상한을 유도했다. 단일 차수 문제는 별개다.

Lean에서는 실수 최소해의 존재·유일성 및 [약미분 부분적분](TetrationEnergy/UnitParts.lean)을 증명했다. 실제 크네저 좌표와 복소해석 추정의 연결은 수기 증명 단계다.

밑의 구간과 표의 수치는 `python -B checks/convergence_range.py`로 검산할 수 있다. Python과 python-flint를 사용한다.

## 실수 최소해

[real_minimum](TetrationEnergy/Witness.lean#L79)은 모든 실수 L과 모든 정수 k ≥ 3에서 다음 한도를 만족하는 가장 작은 양의 r이 존재하고 그때의 도함수 벡터가 유일함을 보인다.

```math
\sum_{j=1}^k j^4 \left(\frac{\|u_j\|_2}{j!\,r^j}\right)^2 \le (\log k)^2.
```

- [SobolevJets](TetrationEnergy/SobolevJets.lean)에서 u₁,…,uₖ는 [0,1]의 실수 L² 원소다. 연속한 두 성분은 시험함수에 대한 부분적분으로 연결한다. 시작값은 1이고 f(x)=exp(Lx)에 대해 g∘f=f′g의 양 끝 미분값을 k−1차까지 맞춘다. 약미분 벡터와 끝점의 선형 식을 직접 정의했다. 표준 Hᵏ 함수공간과의 양방향 동치 전체는 형식화하지 않았다.
- [SmoothJets](TetrationEnergy/SmoothJets.lean)와 [Witness](TetrationEnergy/Witness.lean)에서 0 근방에는 1, 1 근방에는 Lx인 매끄러운 함수를 구성했다. 0 근방에서 접합식 자체가 성립한다. 크네저 함수 없이 모든 차수의 허용 집합이 비어 있지 않음을 얻는다.
- [JetImage](TetrationEnergy/JetImage.lean)와 [JetMinimum](TetrationEnergy/JetMinimum.lean)은 가중 자료의 닫힘·볼록성·영벡터 배제, 힐베르트 사영, 스케일 비교와 엄격 볼록성을 사용한다.

## 다중 차수 Lean 수렴 정리의 남은 조건

[최소해의 균등 오차](TetrationEnergy/UniformRate.lean#L61)는 아래 조건에서 **O((log k)/k^{3/2})**다. [존재·유일성과 균등수렴](TetrationEnergy/SeamError.lean#L114)까지 연결했다. [바깥 호의 감쇠](docs/OuterDecay.md)와 [원통 적분 분해](docs/SeamRate.md)에서 기하 조건과 계산을 볼 수 있다.

1. [Charts](TetrationEnergy/SeamError.lean#L64)는 실제 원통 좌표와 경로의 조건이다. 코시 적분, 감김수, 두 극의 조건과 모서리의 균일 상한을 Lean에서 구성해야 한다. 이 자료에서 [두 끝 적분과 나머지로의 분해](TetrationEnergy/SeamError.lean#L89)를 증명했다.
2. [Comparison](TetrationEnergy/JetTransfer.lean)은 크네저 속도의 원판 정칙성, 국소 이차 나머지와 실제 노름에 맞는 허용 미분 자료를 요구한다. [파르세발 추정](TetrationEnergy/SecondDerivative.lean)으로 경쟁 에너지 상한을 얻는다.

[장벽의 적용 범위](TetrationEnergy/AngleRange.lean#L47)도 구분해야 한다. a>1이고 위쪽 고정점 P가 0<(log a) Im P<π를 만족하면 Re f′(P)>0과 a<exp(π/2)는 동치다. 등호에서는 P=i가 되어 수직 방향 감쇠가 사라진다. 이 범위가 수렴의 모든 가정을 보장하지는 않는다.

## 수직선의 양수성과 정규족

- [유한 차수 반례](docs/FiniteSign.md)에서 밑 e, 3차의 실제 최소해와 절단식에 음의 실수부가 나타난다. [구간 검산 코드](checks/vertical_sign.py)는 Python과 python-flint로 실행한다.
- [크네저 좌표의 각도 비교](docs/VerticalAngle.md)는 수직선 위 양수성의 수기 증명안이다. 실수 부등식의 마지막 부호 계산만 Lean으로 검증했다.
- [정규족을 통한 수렴 경로](docs/CylinderLimit.md)는 두 잔여 적분을 피한다. 경쟁 에너지, 원통 기하와 이차 장벽을 사용한다. 극한의 상수성은 Lean으로 확인했다.

## 단일 차수 최소해의 별도 검산

[구간 검산 코드](checks/single_energy.py)는 밑 2와 e에서 k차 미분의 제곱적분만 최소화한 뒤 다중 차수 에너지를 측정한다. `python -B checks/single_energy.py`로 3~128차와 160·192·256차를 검사하고 `--steps`를 붙이면 인접한 최소해의 변화량과 직교 사영 상한을 비교한다. Python과 python-flint 0.9.0을 사용했다. 이 항목은 수기 증명에 앞서 진행한 유한 차수 수치 실험이다.

[변화량의 입력과 출력 분리](docs/ProjectionBounds.md)는 르장드르 입력을 기준으로 높은 성분을 제어하고, 복소 원판의 추정으로 낮은 미분 항의 비율을 제한하는 수기 논증이다. [검산 코드](checks/projection_modes.py)는 `python -B checks/projection_modes.py`로 두 밑에서 총 22개 사례를 검사한다. 차수를 공백으로 구분해 지정할 수 있다.

### 증폭률과 실제 변화의 비교

[실제 방향](checks/actual_direction.py)은 D, Δ, A², Q와 처음 16개 르장드르 성분의 교차항을 계산한다. [증폭률 하한](checks/direction_lower.py)은 실제 변화에 대한 내적을 단항식에서 구하고, 그 선형함수를 르장드르 기저로 옮겨 최악 증폭률의 하한을 준다. 두 스크립트 모두 인자 없이 실행하면 밑 2와 e에서 64·96·128·160·192차를 검사한다. 한 번에 결과 한 행씩 JSON을 출력한다.

인접 차수까지 확인하려면 아래와 같이 실행한다. 첫 인자는 밑이고 나머지는 k에서 k+1로 옮기는 각 단계의 k다. 높은 차수는 한 건에 수십 초가 걸릴 수 있다.

```powershell
python -B checks/actual_direction.py 2 159 161 191 193
python -B checks/actual_direction.py e 191 193
```

각 행에서 `amp`는 S/b, `realGain`은 실제 증폭률, `bound`는 DΔ이다. E‖U‖²는 `Eupper - Eerror`와 `Eupper` 사이에 있다. 하한 스크립트의 `worst_lower`는 최대 증폭률의 하한이다. 수치는 구간 검사 후 출력용으로 반올림한다.

### 두 계수로 계산하는 최소해의 변화

[공통 삼각 분해와 증명](docs/SharedFactors.md)은 같은 접합 행렬에서 최소비용과 변화량을 얻는 방법을 다룬다. [입력 계산](checks/shared_factors.py)과 [출력 및 누적 상한](checks/seam_columns.py)은 python-flint 0.9.0을 사용한다. 아래 명령에서 2를 e로 바꾸면 두 번째 밑을 검사한다.

```powershell
python -B checks/shared_factors.py 2 194
python -B checks/seam_columns.py 2 194
python -B checks/seam_columns.py 2 291 32 64 96 128 159 160 161 191 192 193 208 223 224 225 240 255 256 257 272 287 288 289
python -B checks/seam_columns.py 2 291 --sum 32 64 96 128 160 192 224 256 289 290
```

첫 두 인자는 밑과 행렬 크기 n이다. 기본 계산 범위는 3부터 n−1까지다. 입력 계산에서 세 번째 인자는 선택 사항인 십진 정밀도다. 출력 계산에서 뒤에 차수를 지정하면 해당 행만 출력한다. `actual`은 변화량 제곱, `upper`는 두 항의 상쇄를 무시한 제곱 상한이다. `--sum`에서는 `Q`가 최소해 자체의 에너지이며 `upper`는 그 **제곱근**의 누적 상한이다. 각 명령은 독립적이며 291차 행렬 계산은 수 분 걸릴 수 있다.

### 이동한 원판과 테일러 계수

[수기 증명과 검산](docs/ShiftedDisk.md)은 원판 중심을 옮긴 충분조건과 정규화한 테일러 계수의 제곱 성장 조건을 다룬다. [기하 보조정리](TetrationEnergy/ShiftedDisk.lean)는 빌드와 공리 검사에 포함된다. [구간 검산](checks/shifted_disk.py)은 다음과 같이 재현한다.

```powershell
python -B checks/shifted_disk.py 2 320 32 64 96 128 160 192 224 256 288 290 320
python -B checks/shifted_disk.py e 320 32 64 96 128 160 192 224 256 288 290 320
```

`maxUpper`, `peak2`는 1차부터 해당 차수까지 누적한 원판 상한과 가중 테일러 합의 최댓값이다. `avg`는 직전 출력 다음 차수부터 현재 차수까지 새 항의 평균이다. `shift`는 선택한 차수의 원판 계수합이다. 두 번째 인자는 행렬 크기이며 이 범위 전체에서 매 차수의 상한을 계산한다.

### 접합 밀도와 최고차 미분의 감쇠

[베른슈타인 전개와 수기 증명](docs/BernsteinDensity.md)은 행렬식의 부호를 이용해 양의 가중치를 구성하고 두 끝점에서 고정점까지의 거리로 최소비용 계수를 제한한다. [구간 검산](checks/bernstein_density.py)은 `python -B checks/bernstein_density.py 2 128`과 `python -B checks/bernstein_density.py e 128`로 재현한다. 접합 밀도의 계수와 커널을 두 가지 식으로 대조한다.

### 단일 차수 최소해의 가운데 계수

[남은 차수와 가중합](docs/MiddleTail.md)에서 최고차 부근의 지수 감쇠와 낮은 차수의 영향을 제어하는 방법을 다룬다. [유한합과 거듭제곱 보조정리](TetrationEnergy/MiddleTail.lean)는 빌드에 포함했다. [재현 코드](checks/middle_tail.py)는 `python -B checks/middle_tail.py 2 320`으로 실행한다. 밑을 e로 바꿀 수 있다. 마지막에 `--direct`를 붙이면 지정한 한 차수만 원래 연립방정식으로 풀고 가운데 합을 구간별로 나눈다. 차수 0을 선택하면 이론 상수만 계산한다. [역순 가중치 검산](checks/reversed_weights.py)은 `python -B checks/reversed_weights.py 128`로 두 밑에서 실행한다.

[접합 가중치의 확률과정과 실제 최소해의 변화](docs/DensityProcess.md)에서는 밑 e의 가중치 양 끝 감쇠와 분산 분해, 두 밑의 실수 구간 변화량을 다룬다. [확률과정 검산](checks/density_process.py)은 `python -B checks/density_process.py 4 8 16 32 64 96 128 192`, [실제 변화량 검산](checks/real_variation.py)은 `python -B checks/real_variation.py 192`로 재현한다.

[단일 차수 최소해의 선택 조건](docs/Selection.md)에서 이동 평균의 수렴 조건, 밑 e의 분산 동치, 실제 최소해 근처의 거리 상한을 다룬다. 프로젝트 루트에서 다음 명령으로 수치표를 재현한다.

- `python -B checks/choice_variance.py 4 6 8 16 32 64 96 128 192`
- `python -B checks/real_operator.py 16 32 64 96 128 160 192`
- `python -B checks/real_response.py 32 64 96 128 160 192 224 256 288 320`

## 실수 조건으로 해가 하나로 정해지는 범위

[Lean의 필요충분조건](TetrationEnergy/Single/Above/Sharp.lean)은 $`a>1`$에서 충분히 높은 곳의 $`\log T'`$ 볼록성이 해를 하나로 정할 필요충분조건이 $`a\le e^{1/e}`$임을 보인다. 이 범위를 넘으면 [서로 다른 해의 구성](docs/General/AboveConvex.md)이 가능하다. 전 구간에서 엄격한 볼록성을 요구해도 같다.

## 재검증

Python 3.10 이상과 elan이 설치되어 있으면 `python -B ci/verify.py --cache --fresh`로 처음부터 검사할 수 있다. 기존 빌드를 빠르게 확인하려면 `python -B ci/verify.py`만 실행한다. 아래는 각 Lean 명령을 따로 실행하는 방법이다.

프로젝트 폴더에서 실행한다. 첫 줄로 병렬 작업 수를 제한해 메모리 사용을 줄인다.

```powershell
$env:LEAN_NUM_THREADS = '3'
lake build
lake env leanchecker --fresh Verify
```

`lake build`는 [전체 라이브러리](TetrationEnergy.lean)와 [검증 파일](Verify.lean)을 빌드한다. `Verify`는 주요 정리의 공리를 출력하고 가져온 프로젝트 선언 전체를 검사한다. `propext`, `Classical.choice`, `Quot.sound` 이외의 공리에 의존하는 선언이 있으면 실패한다. `leanchecker --fresh`는 `Verify`와 그 의존 모듈의 선언을 새 환경에서 Lean 커널로 다시 검사한다. 각 정리의 명시적인 가정은 정리문에서 확인한다.

새 환경에서 처음 빌드하기 전에 캐시를 받으려면 프로젝트에서 쓰는 Mathlib 모듈만 지정할 수 있다. 기존 빌드가 준비되어 있으면 생략한다.

```powershell
$imports = Get-ChildItem TetrationEnergy -Recurse -File -Filter '*.lean' |
  Select-String -Pattern '^import (Mathlib(?:[.][A-Za-z0-9_]+)*)\s*$' |
  ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique
if ($imports) { lake exe cache get @imports }
```
