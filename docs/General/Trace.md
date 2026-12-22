# 끝점의 값을 빼고 가중치를 더 낮추는 방법

[가중 푸리에 하한](WeightedSymbol.md) · [수직선 보간](VerticalCut.md) · [극한의 분류](Lift.md) · [새 각도 구간](TraceStrip.md)

**정리.** [VerticalCut §2](VerticalCut.md)의 두 원판, 외부 사상, 정확한 이동식과 [Lift §1](Lift.md)의 조건을 가정한다. [SmallAngle §5 식 (11)](SmallAngle.md)의 끝 전개도 가정한다. $`1/2<d<1,\ 0<\delta<\pi`$라고 하자. 이때
```math
                \sigma=\nu-1>1/2
```
이면 단일 차수 최소해와 비용이 최솟값의 고정 배수 이내인 모든 허용 함수열은 크네저 속도로 각 고정 차수까지 균등수렴한다. 이 글은 수기 증명이다. 지수 조건의 밑에 따른 범위는 [Lean에서 확인했다](../../TetrationEnergy/Single/General/TraceCut.lean).

## 1. 끝점의 정칙 부분을 분리한다

[가중 푸리에 하한](WeightedSymbol.md)의 기호를 쓴다. 이 글에서 $`a=e^{iT}`$는 원판의 경계점이며 지수함수의 밑은 $`e^L`$이다. $`X(a)=Y(a)=P\notin\mathbb R,\ f(P)=P,\ f'(P)=e^\Lambda\ne1`$이다.
```math
             1/2<A<\min(d,\sigma),\qquad r=A-1.
```
실수 다항식 $`B`$에 대해 $`T_B(P)=B(P),\ T_B(\bar P)=B(\bar P)`$인 실수 일차 이하 다항식과 $`C_B=B-T_B`$를 쓴다. $`F_B=B(X)/X',\ G_B=B(Y)/Y'`$로 두고 [VerticalCut](VerticalCut.md)의 $`\lambda=r`$인 식을 이용해
```math
  \widetilde{\mathcal N}(B)=|B(P)|+\mathcal N(C_B),\qquad
  \widetilde{\mathcal E}(B)=\mathcal E(C_B)
```
라 하자. $`\rho=|w-a|,\ v=1-w/a`$로 놓는다. $`V=X,Y`$에서 끝 전개와 쾨니히스 함수의 정칙 역함수에 의해
```math
 V=P+c_V v^\beta(1+O(\rho^d)),\quad
 V'=-\beta c_V a^{-1}v^{\beta-1}(1+O(\rho^d)),\quad c_V\ne0.       \tag{1}
```
닫힌 원판 쪽에서 균일하고 다른 끝에서는 켤레다. $`C_B(P)=0`$이므로 $`F_{C_B},G_{C_B}=O_B(\rho)`$다. $`|D_i^r/S_i|\asymp \rho^{A-3/2}`$이므로 가중 하디 함수의 크기가 $`O_B(\rho^{A-1/2})`$로 제곱적분 가능하다. 내부의 콤팩트 집합에서 $`B`$와 각 고정 차수 도함수는 $`\widetilde{\mathcal N}(B)`$의 상수배 이하다. 일차식의 두 계수가 $`|B(P)|`$의 상수배 이하이기 때문이다.

보일 부등식은 충분히 큰 $`n`$에서
```math
 F_B-G_B=O(w^n)\quad\Longrightarrow\quad
 \widetilde{\mathcal N}(B)
 \le C\bigl(|B(0)|+\|P_{\ge n}\widetilde{\mathcal E}(B)\|_2\bigr) .    \tag{2}
```
$`C`$는 $`B,n`$에 무관하다. 특히 차수 상한을 가정하지 않는다.

## 2. 내부 극한에서 일차식도 사라진다

(2)가 실패하면 $`n\to\infty`$인 부분수열에서 좌변이 1이고 우변의 괄호가 0으로 가도록 택할 수 있다. $`B_n\to H`$가 $`U`$ 안에서 국소 균등하고 $`T_{B_n}\to T_*`$가 계수별로 성립하도록 다시 부분수열을 잡는다. 그러면
```math
 H(0)=0,\qquad H(Y)=f'(X)H(X),\qquad \mathcal N(H-T_*)\le1 .
```
가운데 식에는 원점에서 사라지는 차수가 무한대로 간다는 사실을, 마지막 식에는 유한 개 하디 계수의 극한을 쓴다.

반지름을 따라 $`w\to a`$로 보낸다. 하디 점평가 상계에서
```math
 (H-T_*)(V(w))=O(\rho^{-r}\rho^{d-1})=O(\rho^{d-A})\longrightarrow0 .
```
그러므로 $`T_*(P)=f'(P)T_*(P)`$이고 $`T_*=0`$이다. 이제 [Lift 식 (6)](Lift.md)에서 $`A<\sigma`$이므로 상수 모드만 남고 $`H(0)=0`$에서 $`H=0`$이다.

이하 $`C_n=C_{B_n},\ T_n=T_{B_n}`$라 하자. $`F=F_{C_n},G=G_{C_n}`$는 [가중 푸리에 정리 §2](WeightedSymbol.md)의 내부 및 반대쪽 호의 소멸, 외부 고주파 소멸, 정확한 이동을 만족한다. 단, $`F-G`$의 고차 영점은 잃었다. $`W=e^{h/2}D_i^r`$를 그 글 §4대로 정하고
```math
 J_B=W(F_B-G_B)/S_i,\qquad K=\bar W\mathcal O_{C_n}/S_e
```
로 쓴다. $`J_{C_n}`$은 $`H^2`$에서 유계이고 내부에서 국소 균등하게 0이므로 계수별 수렴과 다항식의 조밀성에서 약하게도 0으로 간다. $`K`$는 원주 $`L^2`$에서 유계이고 $`\|P_{\ge n}K\|_2=o(1)`$이다. $`J_{B_n}`$은 $`n`$차 영점을 갖지만 일반적으로 $`H^2`$에 들지 않는다. $`J_{C_n}`$에는 그 영점 조건을 적용할 수 없다. §4에서 영점을 가진 $`J_{B_n}`$ 전체에 연산자를 먼저 적용하고, 일차식에 해당하는 부분을 상쇄한 뒤에만 $`J_{C_n}`$과 비교한다.

## 3. 승수에 영점 하나를 지정한다

$`\gamma=\pi(1-A)\in(0,\pi/2)`$이고 $`\mathcal B,\mathcal M`$은 [가중 푸리에 식 (6)](WeightedSymbol.md)이다. 그 글의 승수 부등식 (7)을 다음 추가 조건과 함께 얻을 수 있다.
```math
 s_*=-\Im\beta+i(d-A),\qquad
 m(s_*)=1+\int_0^\infty k(\tau)e^{(A-\beta)\tau}d\tau=0 .          \tag{3}
```
실제로 $`A/\sigma,A/d\in(0,1)`$이다. [그 글 §3](WeightedSymbol.md)의 두 교차점에서 모두 $`2\pi`$를 빼지 않는다. 따라서 $`x=-s\to\infty`$에서 두 편각은 각각 $`\pi-Y+o(1)`$, $`Y+2\pi A-\pi+o(1)`$이다. $`s`$가 증가하면 $`\mathcal B/\mathcal M`$의 연속 편각은 $`2\pi A`$에서 0으로 간다.
```math
 b_*(s)=\frac{s-s_*}{s-\bar s_*},\qquad
 b_*(s)=1-2(d-A)\int_0^\infty e^{-(d-A)\tau} e^{i(s-\Re s_*)\tau}\,d\tau .
```
위쪽 반평면에 영점 하나를 갖고, 실수선에서 편각이 $`0`$에서 $`2\pi`$로 간다. 그러므로 $`e^{i\gamma}b_*\mathcal B/\mathcal M`$의 연속 편각은 $`2\pi`$를 빼면 양 끝이 $`-\gamma,+\gamma`$가 된다.

이후 [같은 페예르 근사](WeightedSymbol.md)를 적용해 $`b_*(s)`$에 $`z(s)=(s-i)/(s+i)`$의 다항식을 곱한다. 다항식은 $`z=1`$에서 1이다. 실수선에서 양의 하한을 얻고 $`m(s_*)=0`$도 유지된다. 두 라플라스 표현을 곱할 때의 핵은 두 핵의 합과 양의 반직선에서의 합성곱의 합으로 $`L^1`$이다. 이 핵을 매끄러운 콤팩트 지지 핵으로 근사하면 $`s_*`$에서의 오차도 $`L^1`$ 오차 이하다. $`\int b(\tau)e^{is_*\tau}\,d\tau\ne0`$인 고정된 $`b\in C_c^\infty((0,\infty))`$를 잡을 수 있다. 예를 들어 한 양의 점 근방에서 충분히 좁은 음이 아닌 범프를 쓴다. 그 오차를 이 적분으로 나눈 만큼 $`b`$를 빼면 (3)이 정확히 성립하고 실수선의 양의 하한도 유지된다.

## 4. 하나의 시험함수로 영점과 적분 가능성을 동시에 얻는다

[가중 푸리에 §5](WeightedSymbol.md)의 $`\varphi_\tau`$를 쓰고
```math
 M_\tau(w)=\frac{\varphi_\tau(w)-a}{e^\tau(w-a)}
            \frac{\varphi_\tau(w)-\bar a}{a-\bar a},\quad
 \mathcal L J=\int_0^\infty k(\tau)e^{\tau/2}
                M_\tau(w)J(\varphi_\tau(w))\,d\tau
```
라 둔다. $`M_\tau(a)=1`$이고 $`-a`$와 $`\bar a`$의 모든 원상에서 0이다. 여기서 $`-a`$는 $`a`$의 다른 원상이다. $`\tau`$는 콤팩트 지지에 한정되므로 이 유리함수와 도함수들은 닫힌 원판에서 균일하게 유계다. $`J^\#(w)=\overline{J(\bar w)},\ \mathcal L^\# J=(\mathcal L(J^\#))^\#`$라 쓰자.
```math
                 \mathcal R=1+\mathcal L+\mathcal L^\# .
```
$`\mathcal L,\mathcal L^\#`$은 $`H^2`$에서 유계다. $`H^2`$가 아닌 정칙함수에는 내부에서 적분을 정의한다. 내부 콤팩트 집합의 상은 콤팩트하므로 정칙이고, 세 항이 모두 원점의 $`n`$차 영점을 보존한다.

**일차식의 기여.** 임의의 실수 일차 이하 다항식 $`T_0`$에 대해
```math
                   \|\mathcal R J_{T_0}\|_{H^2}\le C |T_0(P)|.        \tag{4}
```
실제로 $`h`$의 계수가 $`O(j^{-2})`$이므로 $`|h(w)-h(a)|=O(\rho^{1/2})`$이다. $`|w^j-a^j|\le\min(2,j\rho)`$를 쓰면 된다. (1)에서 $`\mu=A-\beta-1/2`$에 대해
```math
 J_{T_0}(w)=q\,T_0(P)v^\mu+
                 O\!\left(|T_0(P)|\rho^{\Re\mu+1/2}\right)
```
이며 $`q`$는 고정 상수다. $`-1<\Re\mu<-1/2`$이고 나머지의 지수는 $`-1/2`$보다 크다. 같은 근방에서 $`1-\varphi_\tau(w)/a=e^\tau v(1+O(\rho))`$이며 두 거듭제곱의 비는 $`e^{\tau\mu}(1+O(\rho))`$다. $`\varphi_\tau`$가 열린 단위원판을 그 안으로 보내므로 $`1-w/a`$와 $`1-\varphi_\tau(w)/a`$는 모두 실수부가 양수다. 이 반평면의 주로그를 쓰고 안쪽 반지름에서 비의 가지를 확인한다. 따라서 $`J_{T_0}+\mathcal L J_{T_0}`$에서 선두항은 (3)으로 정확히 상쇄된다. 다른 원상은 $`M_\tau`$의 영점으로 지수가 1 증가해 유계다. 이 주장은 $`\tau`$에 균일하다. 실제로 $`a`$의 작은 근방 밖에서는 $`|w-a|`$가 아래로 떨어지고, $`J_{T_0}(z)(z-a)(z-\bar a)`$가 닫힌 원판에서 유계다. 따라서 $`\mathcal L^\# J_{T_0}`$도 $`a`$ 근방에서 유계이고 $`\bar a`$ 근방에서는 켤레 논증으로 상쇄가 일어난다. 반지름에 균일한 제곱적분 상계로 (4)를 얻는다.

**내적.** $`I_n=\mathcal R J_{B_n}`$라 하면 (4)에 의해
```math
 I_n\in w^nH^2,\qquad
 I_n=\mathcal R J_{C_n}+o_{H^2}(1),\qquad
 \int \overline K\mathcal R J_{C_n}\,d\phi=o(1).                    \tag{5}
```
마지막 식에는 $`I_n`$의 유계성과 $`K`$의 고주파 소멸을 썼다.

(5)의 실수부를 취한다. $`K^\#=K,\ J_{C_n}^\#=J_{C_n}`$이므로 $`k(\tau)`$가 복소수여도 두 이동항의 내적은 켤레다. 위상 $`e^{i\gamma}`$는 가중치의 위쪽 끝값에 포함되며 아래쪽은 그 켤레다. 이동하지 않은 항에는 [가중 푸리에 식 (10)](WeightedSymbol.md) 바로 아래의 대각항 하한과 혼합항 추정을 적용한다. 그 내적에 $`2\sin T`$를 곱한 실수부는 $`2\Re\sum_j\alpha_j\langle L_j,L_j-B_j\rangle+o(1)`$ 이상이다. 내적은 첫 인자에 켤레를 취한다. 이동항 $`\mathcal L`$에는 그 글의 식 (13)–(15)와 바로 뒤의 극한 계산을 적용한다. 여기서 $`M_\tau(-a)=0,\ M_\tau(w_j(x))=1+O(e^x)`$가 $`\tau`$에 균일하고, $`\tau`$ 의존성은 매끄러우므로 같은 콤팩트성 및 핵 추정이 성립한다. 특히 $`\bar a=-a`$일 때도 $`|w+a|<\varepsilon`$에서는 $`M_\tau=O(\varepsilon)`$로 출력 노름을 직접 묶고, 그 밖에서만 이동 적분의 콤팩트성을 쓴다. 먼저 $`n\to\infty`$, 다음에 $`\varepsilon\downarrow0`$으로 보낸다. 이 내적에 $`2\sin T`$를 곱하면 $`\sum_j\alpha_j\langle L_j,T_k(L_j-B_j)\rangle+o(1)`$이다. 두 내적이 각각 0으로 간다는 주장은 쓰지 않는다.

이들을 합쳐 2로 나누면 그 글의 (20)을 얻는다. 그 글 §6의 식 (16)–(19)는 끝에서 $`O_n(e^{-A|x|})`$의 감쇠가 있고 정확한 이동식이 있으므로 그대로 성립한다. (3)을 만족하는 승수의 양의 하한으로 $`\mathcal N(C_n)\to0`$이다. $`B_n(P)\to0`$과 함께 정규화에 모순이므로 (2)가 증명되었다.

## 5. 실제 최소해에 적용하기

[수직선 보간](VerticalCut.md)의 (7)–(22)에서 $`\mathcal N,\mathcal E`$를 각각 물결표가 붙은 식으로 바꾼다. 필요한 변경은 다음과 같다.

* $`j\ge2`$인 $`V_j,P_j`$에서 일차식의 외부 로랑 계수는 지수 1 이상이 없다. $`B-T_B`$를 먼저 만들고 그 외부 표현을 전개하므로 두 발산하는 경계식을 따로 적분할 필요가 없다. $`j-1`$차 이상 계수와 (7)의 최고차항 계산이 유지된다.
* 실수 $`z`$가 충분히 멀 때 $`h_z=1/(z-x)`$의 테일러 다항식 $`q_m`$은 $`\overline U\cup\{P,\bar P\}`$를 포함하는 닫힌 원판에서 일차 미분까지 수렴한다. 따라서 양 끝의 값을 뺀 나머지의 오차는 끝 근방에서 $`o(1)|V-P|`$ 또는 그 켤레 이하이다. 각각의 고정 $`j`$에서 $`\mathcal I_j q_m-q_m`$에 (2)를 적용한다. 이 차는 처음 $`j`$개 접합식을 정확히 만족한다. 보간식은 양 끝의 유한 개 미분값으로 결정되므로 계수별로 수렴한다. (1)로 가중 하디 노름에서도 수렴하여 $`\mathcal I_j h_z-h_z`$에 같은 부등식을 얻는다. 외부의 $`(h_z-T_{h_z})(Z)`$에는 동일한 단순극이 있다. 일차식을 빼도 무한대에서 외부 표현은 $`O(1)`$이므로 양의 지수만 취하면 유수 계산이 같다. 따라서 큰 $`j`$에서 [그 글 (10)](VerticalCut.md)이 성립한다.
* $`P_k`$의 국소 균등극한을 식별할 때 §2와 똑같이 끝값 일차식이 0이 된다. 이제 원점 값은 1이므로 [Lift §7](Lift.md)의 유일성으로 크네저 속도를 얻는다. 실축 위에서 $`G_k-P_k\to0`$인 결론은 [VerticalCut §§4–5](VerticalCut.md)의 수직선 적분과 양수 밀도에서 따른다. $`\square`$
