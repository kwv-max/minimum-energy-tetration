# 단일 차수 최소해의 연속 밑 정리

[최소화 문제와 주 논증](../Welding.md) · [매개변수 검산](../../checks/sector_bounds.py) · [푸리에 부등식](../../TetrationEnergy/Single/General/Sector.lean)

**정리.** $`a>e^{1/e}`$, $`L=\log a`$, $`f(z)=e^{Lz}`$로 놓는다. 위쪽 주 고정점의 각도가 $`0<\theta\le\pi/2`$이면 단일 차수 $`k`$ 최소해 $`G_k`$는 $`[0,1]`$에서 크네저 속도 $`\alpha'(0)/\alpha'`$로 균등수렴한다. 이는
```math
 \boxed{e^{1/e}<a\le e^{\pi/2}=4.81047738096535\ldots},
 \qquad a=\exp\left(\frac{\theta}{\sin\theta}e^{-\theta\cot\theta}\right)
```
에 해당한다. 밑을 하나 고정할 때마다 성립하며, 임계점까지 공통인 수렴 속도를 뜻하지 않는다. 정규화와 접합을 지키고 에너지가 최솟값의 고정 배수 이내인 함수열에도 성립한다. 두 경우 모두 각 고정 차수의 도함수도 균등수렴한다.

**검증 범위.** 이 글은 해석적 증명과 일변수 구간 산술을 결합한다. 밑별로 보조 다항식을 맞추는 과정을 없앴다. [Lean 구간 정리](../../TetrationEnergy/Single/Range/Conclusion.lean)는 $`[2,e]`$ 전체를 다룬다. 이 글의 전체 범위에는 [각도 분할을 생략한 증명](SmallAngle.md)도 있다. 두 수기 논증의 전체 형식화는 남아 있다.

## 1. 매개변수와 필요한 부등식

[기하 부록](../WeldingGeometry.md)의 기호를 따른다. $`P=m+iY=R e^{i\theta}`$, $`R=e^{\theta\cot\theta}`$, $`\ell=\log(\theta/\sin\theta)`$, $`\Lambda=\ell+i\theta`$, $`D=2\pi-\theta`$, $`\beta=(D+i\ell)/(2\pi)`$, $`\nu=2\pi\theta/|\Lambda|^2`$다. 주 고정점 각도는 [각도 정리](../../TetrationEnergy/Single/General/AngleRoot.lean)로 정해진다. 다음을 쓴다.
```math
 A=1-\theta\cot\theta,\quad j=\log\!\left(\frac{\tan(\theta/2)}{\theta/2}\right),
 \quad h_0=-\log|\beta|,\quad v_0=.17A,\quad
 C=\frac{1.4A}{4\pi}\sin v_0+\frac{j}{\pi}\tan v_0 ,
```
```math
 b=e^{h_0-j/2-C}\cos v_0,\qquad B=e^{h_0+j/2+C},
 \qquad V=\ell/D+\frac{\pi A}{36\sqrt3\,b},\qquad M=V/\cos V .
```
여기서 $`b`$는 도함수 실수부 하한으로만 쓴다. $`R_*=\max(R,|P-1|)`$로 둔다. 계산에 사용할 일변수 경계는 다음과 같다.
```math
\begin{gathered}
 .33\theta^2<A<.406\theta^2,\quad A\le1,\quad 0<j<.242,\qquad
 .16\theta^2<\ell<.184\theta^2,\quad \ell<.452,\\
 e^{h_0+C}<1.371,\qquad 1+.075\theta<b\le B<1.547,\qquad
 (\pi-\theta)B<\pi,\\
 E=(B/b-1)/2,\quad E_1=E/(1+E)<.16,\quad
 \tfrac12+(\pi/\theta-1)E<.695,\quad E_1+(6-.48\theta)M/\theta^2<.462,\\
 M<\min(.058\theta^2,.091\theta,.143),\quad 11M/\theta^2<\pi/D,\quad
 \pi/(DB)>.43,\\
 D\sin(\pi(\pi-\theta)/D)>4,\qquad
 m+R_*-1>Y\cot(.769\theta),\\
 \theta\le1.2\ \Longrightarrow\ m>1/2,\quad\theta e^{h_0}<\pi/2,\\
 1.2\le\theta\le1.4\ \Longrightarrow\ Y^2e^{2h_0}>R_*^2+2YR_*\theta^2/20 .
\end{gathered} \tag{1}
```

또 $`\theta\le1.4`$에서 $`B<1.44`$다. $`1.4\le\theta\le\pi/2`$에서는
```math
 h_-=\pi\left(e^{h_0}-\frac{e^{j/2}-1}{j/2}\right)>0,\qquad
 \pi/2<T_-=\theta(1+h_-/\pi)<\pi,
```
```math
 e^{h_0}>1.28,\quad m/Y<.18,\quad Y>.999,\quad
 (Y e^{h_0+jh_-/(3\pi)}/\sin T_-)^2>R_*^2+.12 Y R_* . \tag{1a}
```

**검산 방법.** 모든 소수 경계는 유리수다. 검산기는 $`[0,\pi/2]`$를 닫힌 구간으로 나눈다. 대입점마다 값을 검사하는 대신 각 구간의 함수값 전체를 Arb로 감싼다. 원점에서 사라지는 양은 먼저 $`\theta`$ 또는 $`\theta^2`$로 나눈 식을 쓴다. 예를 들어 $`S=\sin t/t,\ U=(1-\cos t)/t^2,\ W=(1-S)/t^2`$이면 $`A/t^2=(U-W)/S`$다. $`U,W`$는 교대급수 10항과 다음 항 크기의 나머지로 감싼다. $`-\log(1-z)/z`$는 24항 이후의 오차가 $`|z|^{24}/(25(1-|z|))`$ 이하다. $`j(t)=\ell(t)-2\ell(t/2)`$를 쓴다. 지수에는 $`1+x\le e^x,\ (e^x-1)/x\le(1+e^x)/2`$를 쓴다. 128비트 8,192개 구간과 192비트 16,384개 구간에서 각각 확인했다.

## 2. 사인 곱으로 얻는 이동 경계

```math
 z=J_0(u)=m-iY\tanh(u/2),\quad
 p=\frac{e^u}{1+e^u},\quad q=1-p,\quad
 g(u)=\log\frac{\sin(\theta p)}{\sin(\theta q)},\quad
 f(J_0(u))=J_0(g(u)+i\theta).
```
실축에서 실수인 가지를 쓴다. $`w=pq=1/(4\cosh^2(u/2))`$다. 직접 미분한 뒤 사인 곱에서 $`p+q=1`$을 쓰면
```math
 \frac1{g'(u)}
 =\frac{\operatorname{sinc}(\theta p)\operatorname{sinc}(\theta q)}
 {\operatorname{sinc}\theta}
 =\prod_{n\ge1,\ \pm}(1+c_{n,\pm}w),\qquad
 c_{n,\pm}=\frac{\theta^2}{n\pi(n\pi\pm\theta)},\qquad
 \sum c_{n,\pm}=A. \tag{2}
```
마지막 등식은 사인 곱의 로그미분이다. 실축에서 $`J=-\log g'`$는 짝함수이고 $`J(0)=j`$이며 양의 반축에서 감소한다. $`0\le J\le Aw`$이므로
```math
 \|J\|_1\le A,\quad\|J'\|_1=2j,\quad
 |J'(x)|\le A w(x)|\tanh(x/2)|\le A/(6\sqrt3).
```

**중앙부.** $`x=|\Re u|\le3,\ |\Im u|\le\pi-.84\theta+Mx`$이면
```math
 1/|w|\ge x^2+(.9)^2(.84\theta-Mx)^2
 \ge\frac{.81(.84\theta)^2}{1+.81M^2}>.56\theta^2 .
```
여기서는 $`\sin y\ge.9y`$를 $`0\le y\le \pi/4`$에서 썼다. 따라서 $`A|w|<.406/.56`$다. 각 인수의 편각의 절댓값은 $`\arcsin(c_{n,\pm}|w|)`$ 이하이고 합은 $`\arcsin(.406/.56)<.82`$보다 작다. 여기서는 $`\arcsin`$의 볼록성을 썼다. 로그의 가지도 실축에서 이 단순연결 영역 전체로 이어진다. 실제로 (2)의 곱이 0이 될 수 없고 $`p,q`$는 극도 영점도 없다. $`x>0,\ 0<s<\pi`$에서 $`w(x+is)`$의 허수부는 음수다. 따라서 위 영역에서는 $`g'`$의 실수부가 양수이고 $`\Im g'(x+is)>0`$이다.

**양 끝.** $`x\ge3`$이면 모든 허수부에서
```math
 \left|g(u)-u+\operatorname{sgn}(\Re u)\ell\right|,\quad
 |g'(u)-1|,\quad |1/g'(u)-1|\ \le 1.2A e^{-x}. \tag{3}
```
실제로 $`|w|\le e^{-x}/(1-e^{-x})^2`$이다. 두 곱과 1의 차이는 절대수렴 전개로 $`A|w|/(1-A|w|)`$ 이하이다. 실축에서 $`g(u)-u`$의 극한을 알고 있으므로 수평 적분으로 첫 부등식을 얻는다. 임의의 고정 높이에서 같은 극한을 갖는 것은 끝에서 수직으로 적분하면 된다. 이 가지는 중앙부와 일치한다. $`|\Re(g-u)|<.52`$이며 $`\Re g'>0`$이다. $`x\ge3,\ 0<s<\pi`$에서도 $`\Im g'(x+is)>0`$이다.

따라서 위 중앙부나 양 끝에서 $`x\ge0,\ 0<s<\pi`$이면
```math
 0<\Im g(x+is)\le s,\qquad \Re g(x+is)\le g(x)\le x . \tag{4}
```
첫 상한은 높이를 고정하고 오른쪽으로 갈 때 허수부가 증가하며 $`s`$로 수렴하기 때문이다. 마지막 두 상한은 수직 적분과 $`g'\le1`$인 실축의 성질이다. (2)를 허수축에 쓰고 적분 평균에 옌센 부등식을 적용하면
```math
 \Im g(x+i\theta)\ge\Im g(i\theta)\ge
 \theta\exp\!\left[-\frac{A\tan(\theta/2)}{2\theta}\right]\ge\theta e^{-1/\pi}>.727\theta .
```
$`A\le1`$과 $`\tan y/y`$의 증가성을 썼다. $`|s|\le\theta`$에서 $`\Re g'>0`$이므로 $`g`$는 단사이며 상이 $`|\Im u|\le .727\theta`$를 포함한다. 고정한 허수부를 따라 실수부가 기울기 $`|g'|^2/\Re g'`$로 증가하고 양 끝에서 무한대로 가기 때문이다.

## 3. 경계 기울기의 부호

[기하 부록 2절](../WeldingGeometry.md)의 주기 코시 적분과 고정점 논증을 쓴다. 그 절의 미지함수는 여기서 $`U`$라 부른다. 닫힌 집합을
```math
 U(-t)=\overline{U(t)},\quad h_0-j/2-C\le\Re U\le h_0+C,\qquad |\Im U|\le v_0
```
로 잡는다. $`\gamma'=\exp U`$에는 $`\Re\gamma'\ge b>1,\ |\gamma'|\le1.4`$가 성립한다. 변환한 함수의 실수부는 $`h_0-J(t)/2`$에서 $`C`$ 이내이고, 허수부의 절댓값은
```math
 A\left(\frac{1.4}{4\pi}+\frac{\pi}{36\sqrt3\, b}\right)< v_0.
```
수축 상수는 $`1.4A/(4\pi)+1.4(2j)/(2\pi b)<.22`$이다. 고정점으로부터 같은 방식으로 $`\theta<\Im u<2\pi`$에서 $`\chi`$를 구성한다. $`\chi(i\pi)=i\pi`$로 정규화하고 $`\sigma=\chi^{-1}`$라 한다. $`\log\chi'=H\circ\chi`$이고 위 경계의 로그 도함수는 $`U`$, 아래 경계의 대응점에서는 $`U+J`$다. 최대원리로 $`b\le\Re\chi'\le|\chi'|\le B`$이다.

정규화한 위 경계를 $`\gamma(t)=X_t+i(\tau(X_t)+2\pi)`$라 쓴다. $`X_t`$는 홀수이고 $`\tau`$는 짝함수다. $`v=x+i\eta`$에 대해 부분적분한 로그의 실수부에서 $`t,-t`$를 짝지으면
```math
 \Im H(v)=\frac1{4\pi}\int_0^\infty -J'(t)
 \log\frac{\cosh(X_t+x)-\cos(\tau(X_t)-\eta)}
 {\cosh(X_t-x)-\cos(\tau(X_t)-\eta)}\,dt . \tag{5}
```
$`x>0`$이면 양수다. 경계에서는 적분 가능한 로그 특이점만 있다. 따라서 $`\tau`$는 양의 반축에서 증가한다.

(5)의 로그비는 코사인 값에 관해 증가하므로 그 값을 1로 놓아 상계한다. 이때 로그비의 절반은
```math
 \min(x,X_t)+\log(1-e^{-X_t-x})-\log(1-e^{-|X_t-x|})
```
이다. $`x\ge0`$에서 선형항의 기여는
```math
 \frac1{2\pi}\int_0^\infty -J'(t)\min(x,X_t)\,dt
 \le\frac1{2\pi}\int_0^\infty J(t) X'_t\,dt
 =\arg\beta\le\ell/D .
```
등식은 끝에서 $`\sigma'(-\infty)=\beta`$인 주기 적분의 극한이다. 가운데 음수항은 버린다. 마지막 항의 기여는 $`X_t'\ge b`$와
$`\int_{\mathbb R}-\log(1-e^{-|x|})\,dx=\pi^2/3`$으로 $`\pi A/(36\sqrt3 b)`$ 이하다. 따라서 $`|\Im H|\le V`$이고
```math
 0\le\tau'(x)\le M\quad(x\ge0),\qquad
 0\le\tan\arg\chi'(t+is)\le M\quad(t\ge0).
```

**허수축의 단조성.** $`d(s)=\chi'(is)>0,\ h=\tau(0)`$로 둔다. $`r=2\pi+h-\Im\chi(is)`$는 $`s`$에 따라 감소한다. 로그 적분의 나머지 부분도 짝지으면
```math
 \log d(s)=h_0+\frac1{2\pi}\int_0^\infty -J'(t)
 \,[\Phi_{X_t}(\tau(X_t)-h+r)-\pi]\,dt,\qquad
 \Phi_X(q)=q+2\arg(1-e^{-X-iq}) .
```
여기서 $`\arg`$는 실수부가 양수인 수의 주편각이다. 식은 $`0<r<2\pi`$에서 $`X_t>0`$인 두 로그를 실수부 부호에 따라 나누고 음의 실수부 쪽에 $`i\pi`$를 보태면 나온다. $`\Phi'_X(q)=\sinh X/(\cosh X-\cos q)>0`$이므로 $`d`$는 감소한다. 또
$`h=\pi-\int_\theta^\pi d(s)ds>0`$이고 $`\Phi_X(\pi)=\pi`$이므로 $`d_0=d(\pi)\ge e^{h_0}`$.

**두 높이.** $`2T=\int_\pi^{\pi+2\theta}d(s)\,ds`$, $`b_*=T+\pi,\ \kappa=Yd_0/\sin T`$로 둔다. $`\int_\theta^{2\pi}d=2\pi`$이고
$`2(T-h)=\int_\theta^\pi d-\int_{\pi+2\theta}^{2\pi}d`$다. 감소성과 (1)에 의해
```math
 \pi\theta/D\le T-h\le b\theta\bigl(\tfrac12+(\pi/\theta-1)E\bigr)
 <.695 b\theta,\qquad \theta<T\le\theta d_0\le\theta B<\pi .
```
각 $`p\in[0,1]`$에 대해 $`R_p=|P-p|`$라 두면
```math
 c_p=\frac{\kappa^2-R_p^2}{2Y R_p}>
 \begin{cases}
 \theta^2/20 &(\theta\le1.4),\\ .06 &(1.4<\theta\le\pi/2).
 \end{cases} \tag{6}
```
실제로 $`1.2\le\theta\le1.4`$에서는 (1)을 쓴다. $`\theta\le1.2`$일 때 $`R_*=R`$이고 $`d_*=e^{h_0}`$라 하자. $`r/\sin(\min(\theta r,\pi/2))`$가 증가하므로 $`\kappa/R\ge d_*\sin\theta/\sin(\theta d_*)`$다. $`1/x-\cot x\ge x/3`$을 적분하면 $`\log(\kappa/R)\ge(d_*^2-1)\theta^2/6`$이다. 또 $`d_*^2-1\ge\theta/\pi`$는 $`(3\pi-\theta)\theta^2\ge(\pi+\theta)\ell^2`$와 동치다. 따라서 $`c_p\ge\log(\kappa/R)/\sin\theta\ge\theta^2/(6\pi)>\theta^2/20`$.

$`1.4\le\theta\le\pi/2`$일 때는 $`k_0(r)=\log d(s)`$로 쓴다. $`0\le r\le\pi`$이면 $`\Phi_X(r)\ge r`$이고 $`r\ge\pi`$이면 $`\Phi_X(r)\ge\pi`$다. $`\tau(X_t)-h\ge0`$이므로
```math
 k_0(r)\ge h_0-\tfrac j2(1-r/\pi)_+,\qquad
 \pi=\int_0^{\pi+h}e^{-k_0(r)}\,dr\le
 e^{-h_0}\left(\pi\frac{e^{j/2}-1}{j/2}+h\right).
```
따라서 $`h\ge h_-`$이다. 또 $`\Phi'_X\ge\tanh(X/2)`$이고, (2)의 각 로그가 $`w`$에 대해 오목해서 $`J(t)\ge4jw(t)`$다. 그러므로
```math
 \int_0^\infty -J'(t)\tanh(X_t/2)\,dt\ge
 2\int_0^\infty J(t)w(t)\,dt\ge 2j/3.
```
여기서는 $`X_t\ge t`$와 $`\int_0^\infty w(t)^2dt=1/12`$를 썼다. $`r=\pi+h`$에서 $`\Phi_X(\pi)=\pi`$와 비교해 $`d_0\ge e^{h_0+jh/(3\pi)}`$를 얻는다. $`d`$의 감소성으로 $`T\ge\theta(1+h/\pi)\ge T_-`$이므로 (1a)가 (6)을 준다. 모든 경우 $`\kappa>R\ge1`$이다.

## 4. 세 띠의 순서

$`v=x+i\eta,\ \sigma(v)=t+is`$라 하자. 대칭으로 $`x\ge0`$만 본다. 기본 영역 $`\tau(x)\le\eta\le\tau(x)+2\pi`$에서는 $`x/B\le t\le x/b`$다. $`\eta=T+j\pi`$의 상을 $`s_j(t)`$라 쓴다. 우선 기본 영역에 놓인 부분만 생각한다. $`s_j'=-\tan\arg\chi'`$이므로 기울기가 $`[-M,0]`$에 있다.

$`s_1(0)`$은 $`[\pi,\pi+2\theta]`$에서 양의 밀도 $`d`$의 중앙값이다. $`d`$의 감소성과 $`b\le d\le B`$에서
```math
 \pi+\theta-E_1\theta\le s_1(0)\le\pi+\theta .
```
실제로 중앙값까지와 그 뒤의 두 적분이 같으므로 좌측 구간 길이는 $`2\theta b/(B+b)`$ 이상이다. $`a_1(t)=2\pi-s_1(t)`$라 쓰면 $`a_1(t)\le\pi-.84\theta+Mt`$다.

**연장.** $`X_c=11/\theta,\ r_c=6/\theta`$로 둔다. [기하 부록 4절](../WeldingGeometry.md)에서처럼 $`T-\pi\le\eta\le T+2\pi`$에 다음 식을 쓴다.
```math
 \sigma(v)=
 \begin{cases}
 2\pi i+g^{-1}(\sigma(v-2\pi i)-i\theta)&(\eta>\tau(x)+2\pi),\\
 i\theta+g(\sigma(v+2\pi i)-2\pi i)&(\eta<\tau(x)).
 \end{cases} \tag{7}
```
경계에서 원래의 식과 일치하므로 정칙이다. $`x\le X_c`$이면 $`Mx<T-h`$이고 $`\tau(x)<T<T+\pi<\tau(x)+2\pi`$다. 따라서 이때는 위아래 모두 한 번이면 충분하다.

* 위로 갈 때는 항상 한 번 내리면 기본 영역이다. 입력의 허수부가 $`0`$과 $`(T-h)/b<.695\theta`$ 사이이므로 2절의 역함수를 쓴다. 도함수의 실수부가 양수인 이유는 $`|\arg g'|<.82`$, $`|\arg\chi'|\le.17`$이기 때문이다.
* $`x\le X_c`$일 때 아래로 연장하는 입력 $`t'+is'`$은 $`-a_1(t')\le s'\le0`$이다. 고정한 $`t'`$에서 $`\Im\chi(t'+is)`$가 $`s`$에 대해 증가하고, 입력을 얻기 전의 높이가 $`T+\pi`$ 이상이기 때문이다. $`s_1`$이 해당 $`t'`$에서 기본 영역에 없는 경우도 고려해야 한다. 이때는 $`\Im\chi(t'+i\theta)>T+\pi`$여야 하는데, 같은 $`t'`$의 아래 변에서 실수부는 $`Bt'\le BX_c/b`$ 이하이고 $`h+MBX_c/b<T+\pi`$다. 따라서 $`s_1(t')`$는 기본 영역에 있다. 2절의 중앙부와 양 끝을 쓰면 $`\Re\sigma'>0`$이다.
* $`x\ge X_c`$에서 아래로 내려가는 횟수 $`n`$은 $`N=1.5+Mx/(2\pi)`$ 이하다. $`n=1`$이면 $`t\ge x/B-.52>r_c`$다. $`n\ge2`$이면 $`x>\pi/M>21.9`$이고 (3)에 의해 모든 중간 단계에서 $`t\ge r_0=x/B-.52N>13`$이다. 이때 $`x>\pi/(.091\theta),\ B<1.7,\ M<.143`$이므로 $`r_0>(1/1.7-.52\cdot.143/(2\pi))\pi/(.091\theta)-.78>6/\theta`$도 성립한다. 도함수의 곱과 그 역수는 모두 1에서 $`\exp(1.2ANe^{-r_0})-1<.001\theta^2`$ 이내다. $`Ne^{-r_0}`$는 감소하고 $`N\le1.5+.143x/(2\pi)`$이다. 무한대에서 이 오차는 0으로 간다.

**양 끝의 도함수.** $`t\ge r_c`$에서 한 번 연장할 때는 (3)의 오차가 $`1.2A e^{-r_c}<.011\theta^2`$ 이하다. 위쪽에서는 역함수의 출력이 $`t`$를 실수부로 갖는다. 아래쪽에서는 $`g`$의 입력 실수부가 $`t`$ 이상이다. 입력의 실수부가 3 이하면 (4)에 의해 불가능하고, 3 이상이면 $`\ell>1.2Ae^{-3}`$을 (3)에 적용한다. 따라서 $`1/\sigma'`$는 기본 영역의 $`\chi'`$에 1에서 $`.011\theta^2`$ 이내인 수를 곱한 값이다. 이에 따라
```math
 1<b-.011B\theta^2\le\Re(1/\sigma'),\qquad
 |\tan\arg\sigma'|\le (M+q)/(1-q)<.072\theta^2,\quad
 q=.011\theta^2\sqrt{1+M^2}.
```

이 구간에서 $`\Re(1/\sigma')<1.495`$도 필요하다. $`\theta\le1.4`$이면 $`B<1.44`$만으로 충분하다. 나머지에는 기본 띠의 $`t\ge0`$에서 다음 조화함수 경계를 쓴다.
```math
 \log|\chi'(t+is)|\le h_0+C+
 .15 e^{-.4t}\frac{\cos(.4(s-\pi-\theta/2))}{\cos(.2D)}. \tag{7a}
```
$`t=0`$에서는 $`j/2<.121`$로 충분하다. 양 수평 경계에서는 $`J(g^{-1}(t))\le J(t)`$ 및
$`e^{.4t}J(t)/2\le e^{.4t}w(t)/2\le(1-.16)(7/3)^{.4}/8<.15`$
를 쓴다. 무한대에서 좌변은 $`h_0`$로 가므로 최대원리가 적용된다.

$`\cos(.2D)>.559`$이고 $`t\ge12/\pi`$다. 위로 연장하는 경우 기본 띠의 실수부가 $`t-.52`$ 이상이며 곱해지는 $`g'`$의 절댓값은 1 이하다. 실제로 $`|s|\le\theta\le\pi/2`$이면 $`\Re w\ge0`$이므로 (2)를 쓸 수 있다. 아래로 한 번 연장하면 기본 띠의 실수부가 $`t`$ 이상이며 곱의 절댓값은 $`1+1.2 e^{-t}`$ 이하다. (7a)로 전자는 $`1.48`$, 후자는 $`1.495`$보다 작다. 기본 띠 자체와 여러 번 내려간 경우에도 같은 상한이다.

전체에서 $`\Re\sigma'>0`$이고 $`x\to-\infty`$에서 $`\sigma'\to\beta`$가 세 띠에 균일하다. 반대쪽은 켤레다. 수평선에서 $`t`$가 실수 전체를 훑고 $`t`$를 고정하면 $`\partial s/\partial\eta=1/\Re(1/\sigma')>0`$이므로 $`\sigma`$는 단사다. 이제 네 그래프가 모두 정의된다. 목표는
```math
 s_1-2\pi<s_{-1}<s_2-2\pi<s_0<s_1 . \tag{8}
```
$`|t|\ge r_c`$이면 연속하는 그래프의 간격이 $`\pi/1.495`$과 $`\pi`$ 사이이므로 성립한다. 이곳에서는 모든 각도에서
```math
 |J_0(t+is)-p|\le R_*+2Y/(e^{r_c}-1)<\kappa\quad(0\le p\le1).
```
$`\theta\le1.4`$이면 (6)에서 $`(\kappa-R_*)/Y\ge\sqrt{1+\theta^2/10}-1>.047\theta^2`$이고 $`2/(\theta^2(e^{6/\theta}-1))`$는 증가한다. 나머지에는 $`\sqrt{1+.12}-1>.058>2/(e^{12/\pi}-1)`$을 쓴다.

**중앙 구간.** $`0\le t\le r_c`$이면 위 추정으로 $`x<X_c`$이다. 위로 연장할 때에도 (4)에 의해 $`t\ge x/B`$임을 쓴다. 따라서 $`s_0,s_1`$은 기본 영역에서 얻고 $`s_2`$는 위로, $`s_{-1}`$은 아래로 한 번씩 연장한다.

$`a_1`$의 기울기를 원점 근처에서 더 정밀하게 잡는다. $`t>0,\ \theta<s<2\pi`$에서 조화함수 $`\Im\log\chi'(t+is)`$는 $`t=0`$에서 0이고 나머지 경계에서 $`V`$ 이하다. 따라서
```math
 0\le\Im\log\chi'(t+is)\le
 \frac{2V}{\pi}\arctan\frac{\sinh(\pi t/D)}{\sin(\pi(s-\theta)/D)} .
```
우변은 $`\zeta=\exp(\pi(t+i(s-\theta))/D)`$로 쓸 때 $`V(1-2\arg((\zeta-1)/(\zeta+1))/\pi)`$이다. 두 꼭짓점에서 좌변이 0으로 가고, 무한대에서 우변은 균일하게 $`V`$로 가므로 최대원리가 적용된다. 미분하면 $`\arctan(\sinh y/c)\le y/c`$임을 알 수 있다 $`(0<c\le1)`$. $`0\le t\le2`$일 때 $`\pi<s_1(t)\le\pi+\theta`$이며 $`D\sin(\pi(s_1-\theta)/D)>4`$이다. $`\tan`$의 볼록성을 적용하면
```math
 0\le a_1'(t)\le M\min(1,t/2) . \tag{9}
```

먼저 $`s_+=s_2(t)-2\pi`$이면 $`0<s_+<\theta`$다. $`t_0=\Re g(t+i s_+)`$는 $`0\le t_0\le t`$이고 $`\Im g(t+i s_+)=s_0(t_0)-\theta`$이다. $`t_0+i\theta`$에서 수직 적분하여
```math
 s_+\ge s_0(t_0)-\theta\ge (T-h-MBt_0)/B
 >.43\theta-Mt>0 .
```
여기서 $`s_0(t)>\theta,\ s_0(t)\le1.695\theta`$도 성립한다.

다음으로 $`t+i s_{-1}=i\theta+g(t_1-i a_1(t_1))`$에서 $`t\le t_1\le r_c+.52`$이다. 이는 $`t_1>3`$일 때 (3), 나머지는 (4)에서 따른다. $`s_1(t_1)`$까지 (9)를 쓸 수 있다. 실제로 이 입력은 원래 $`x<X_c`$에서 $`T+\pi`$ 높이로 들어 올린 점이며 그 수평선분 전체가 기본 영역에 있다. (9)를 적분하면
```math
 \pi-\theta\le a_1(t_1)
 \le \pi-\theta+E_1\theta+M(r_c+.52-1)<\pi-.538\theta.
```
(4)에서 $`s_{-1}\ge\theta-a_1(t_1)>-\pi+1.538\theta>s_1(t)-2\pi`$를 얻는다.

반대 방향에는 $`\pi-\theta\ge\theta`$와 $`\Re g'>0`$을 쓴다. $`t\le1.5`$인 경우
```math
 s_{-1}\le\theta-\Im g(t_1+i\theta)<.273\theta<.43\theta-Mt .
```
$`x\ge1.5`$이면 $`\cos\theta\ge0`$이어서 $`|w(x+i\theta)|\le e^{-x}`$이다. (2)에서
$`|g'(x+i\theta)-1|\le A e^{-x}/(1-e^{-1.5})`$이며, 수평 적분으로 $`t\ge1.5`$일 때
```math
 s_{-1}/\theta\le1-\Im g(t_1+i\theta)/\theta<.83e^{-t}<.43-Mt/\theta .
```
마지막 비교에는 $`1.5\le t\le3`$에서 $`.43-.091t`$와 볼록함수를 양 끝에서 비교한다. $`3\le t\le r_c`$에서는 $`.43-.058\cdot6=.082`$로 충분하다. 따라서 $`s_{-1}<s_+`$이고 (8)이 성립한다.

겹침 구간 $`s_{-1}\le s\le s_+`$에서는 $`-\pi+1.538\theta\le s\le\theta`$이다. $`J_0(is)=m+Y\tan(s/2)`$는 (1)에 의해 $`[1-R_*,R]`$ 안에 있다. 항등식
```math
 (\cosh t+\cos s)(|J_0(t+is)-p|^2-R_p^2)
 =2Y((m-p)\sin s-Y\cos s) \tag{10}
```
으로 고정한 $`s`$에서 거리의 제곱은 $`t=0`$과 무한대에서의 값 사이에 놓인다. 따라서 이 구간에서도 $`|J_0-p|\le R_*<\kappa`$이다.

**세 사상.** (8)로 [기하 부록 5절](../WeldingGeometry.md)의
$`w=\cos T-i\sin T\tanh(v/2)`$와 $`J_0(\sigma(v))`$를 그대로 쓴다. 높이 구간 $`(T,T+\pi),(T+\pi,T+2\pi),(T-\pi,T)`$가 각각 $`Z,X,Y_1`$에 대응한다. 각 상의 각도 폭이 $`2\pi`$ 미만이어서 단사이고 (7)에 의해 $`Y_1=f(X)`$다. $`s_1(0)-2\pi>-\pi,\ s_0(0)<\pi`$이므로 $`Z`$만 무한대에서 극을 가지며 $`Z(w)=\kappa w+O(1)`$이다. $`w=0`$에서 $`X`$에 해당하는 $`v`$는 $`i(\pi+2T)`$이고 $`\sigma(v)=i(\pi+2\theta)`$이므로 $`X(0)=0,\ Y_1(0)=1`$이다. $`\theta=\pi/2`$이면 $`\sigma(v)=2\pi i`$가 위쪽 접합선에 놓이며 두 표현이 그 점에서 일치한다. 두 열린 상의 합집합 $`U`$는 $`s_1-2\pi<s<s_0`$로 주어진다. 따라서 $`[0,1]\subset U`$이고 겹침의 폐포에서 $`|z-p|\le\kappa-\epsilon`$이다. 여기서 $`\epsilon>0`$은 밑에 따라 정한다. 두 끝의 전개는 [기하 부록 6절](../WeldingGeometry.md)과 같다. $`d=\Re\beta`$에 필요한 범위는 $`.75\le d<1`$이다.

## 5. 외부 적분 경로를 부호로 정하기

$`p\in[0,1]`$를 고정한다. 단위원 위쪽 반원에서 $`|Z-p|<\kappa`$인 부분은 끝점 $`e^{iT}`$을 포함하는 한 구간이다. 두 호에서 $`t=|\Re\sigma|`$가 0에서 무한대로 증가할 때 그 끝점으로 향한다. $`t\ge r_c`$에서는 앞 절의 경계를 쓴다. 나머지에서 (10)에 의해 조사할 부호는
```math
 C_p(s)-c_p(\cosh t+\cos s),\qquad
 C_p(s)=((m-p)\sin s-Y\cos s)/R_p .
```
왼쪽 호에서는 $`s=-a_1(t)`$이다. $`|C_p'|\le1`$과 (9)에 의해 도함수는
```math
 (1+c_p)Mt/2-c_p\sinh t\qquad(t>0)
```
이하다. 이 상한이 음수가 되는 것은 $`\theta\le1.4`$이면 $`(1+20/\theta^2).058\theta^2/2<1`$에서 나온다. $`\theta>1.4,\ c_p\ge.08`$이면 $`(1+1/.08).143/2<1`$로 충분하다.

$`\theta>1.4,\ c_p<.08`$인 경우에는 위 상계에서 $`Mt/2`$를 $`M`$으로 바꾼 뒤 영점에서 부호를 판정한다. (1a)에서 $`\kappa/Y>1.28`$이다. $`(p-m)/R_p\le1/2`$이면 $`m/Y<.18`$이므로 $`|p-m|\le Y/\sqrt3`$이고 $`\kappa^2/Y^2\le4/3+.16\cdot2/\sqrt3<1.28^2`$가 되어 모순이다. 또 $`Y>.999,\ 0\le m<1`$이므로 $`Y/R_p>1/2`$이다. $`\pi/2\le a_1<\pi`$에서 $`C_p(-a_1)>1/2`$이고 영점에서는 $`c_p\cosh t\ge1/2`$다. 따라서 $`c_p\sinh t>.49>(1+c_p)M`$이다. (9)의 상한 $`M`$을 쓰면 영점에서 도함수가 엄격히 음수다.

오른쪽 호에서는 $`s=s_0(t)\in(\theta,1.695\theta]`$이다. 영점에서는 $`C_p>0`$이고 $`C_p'>0`$이다. $`s\le\pi/2`$이면 $`m-p>0`$이어야 하고, $`s>\pi/2`$이면 $`R_p C_p'\ge m\cos s+Y\sin s=R\cos(s-\theta)>0`$이기 때문이다. 따라서 $`s'_0\le0`$에서 모든 내부 영점의 도함수가 음수다. 이로써 양쪽 모두 끝점으로 가며 음의 구간에 들어가면 다시 나올 수 없다.

단위원판에서 다음과 같이 놓자.
```math
 F_p(z)=z(Z(1/z)-p)/\kappa,\qquad H_p=\log F_p,\qquad H_p(0)=0 .
```
$`p\in U`$이고 $`F_p(0)=1`$이므로 닫힌 원판에서 연속인 로그를 취할 수 있다. 실축 대칭에 의해 계수는 실수다. $`h_p=\Re H_p`$가 위쪽 반원에서 음인 구간의 양 끝 각도를 $`\alpha_0,\alpha_1`$, 그 코사인을 $`A_0,A_1`$이라 한다. 두 끝은 0과 $`\pi`$도 허용한다. $`D_a(z)=1-2az+z^2`$라 놓으면
```math
 W(z)=\frac{D_{A_0}(z)D_{A_1}(z)H_p(z)-H_p'(0)(z-z^3)}{z^2}
```
는 원판에서 정칙이고 경계에서
```math
 \Re W(e^{ix})=4(\cos x-A_0)(\cos x-A_1)h_p(e^{ix})\ge0
```
이며 음의 구간 안에서 엄격히 양수다. 평균값 성질로 $`\Re W(0)>0`$이다. 따라서 $`H_p'(0)=0`$이면 $`H_p''(0)>0`$이다.

원점에서 위쪽 반원판으로 향하는 짧은 반직선을 정한다. 일차항이 0이면 양의 허수축을 택한다. 일차항이 양수면 $`2\pi/3`$, 음수면 $`\pi/3`$ 방향을 택한다. 그 위에서 어떤 $`c>0,\ 0<r_0<1`$에 대해
```math
 h_p(z)\le-c|z|^2\qquad(0<|z|\le r_0)
```
이다. 이 경계는 $`p`$의 작은 근방에도 성립한다. 허수축에서는 근방의 모든 일차항이 실수부에 기여하지 않기 때문이다.

이 선분이 속한 $`\{h_p<0\}`$의 원판 내 연결 성분은 음인 경계점에 닿는다. 그렇지 않으면 성분의 모든 경곗값이 음이 아니어서 최솟값 원리에 모순이다. 선분에서 그 경계점까지 음인 열린 부분 안에서 연결한 뒤, 아래 반평면으로 간 부분을 켤레로 접으면 위쪽의 음인 구간에 닿는다. 콤팩트한 연결 부분은 열린 음의 영역 안에서 위쪽으로 조금 밀어 꺾은선으로 대체할 수 있다. 경계의 음인 구간을 따라 원판 안쪽으로 조금 들어간 경로를 더하면 끝점 $`e^{iT}`$으로 가는 짧은 반지름에 닿는다. 아래쪽은 켤레대칭으로 택한다.

이 경로에서 원점 근처를 뺀 닫힌 부분의 엄격한 부등식도 $`p`$의 작은 근방에서 유지된다. $`[0,1]`$의 유한 부분덮개를 택하면 유한 개의 경로면 충분하다. [주 논증 3절](../Welding.md)에서 $`p`$는 바깥 적분 변수이므로 경로가 $`p`$에 따라 달라도 된다. 안쪽 적분의 상한만 쓰므로 경로를 가측적으로 선택할 필요도 없다. $`w=1/z`$로 돌아가면 끝점에서의 반지름은 $`|w|=1+|w-e^{\pm iT}|`$를 준다. 양 끝에서는 (6)과 연속성에 의해 $`|Z-p|\le\kappa-\epsilon`$도 성립한다. 필요하면 $`\epsilon`$을 줄인다. 무한대에서 $`n=k+j,\ j\ge0`$에 대해 $`\kappa^{k-1}`$과 상수를 제외한 상한은
```math
 k\int_0^{r_0}r^{j+1}e^{-c(k-1)r^2}\,dr\le C r_0^j .
```
$`k=1`$은 직접 적분한다. 나머지 콤팩트 부분에서는 두 비 $`|Z-p|/(\kappa|w|),1/|w|`$가 1보다 작은 상수 이하다. 따라서 원래의 높은 푸리에 성분 추정이 성립한다.

## 6. 극한 식별과 결론

[극한 식별 부록](../WeldingLimit.md)의 연장 논증에서 새로 필요한 경계를 적는다. 기본 영역에서는 $`s_1-2\pi\le-\pi+\theta<-1.5,\ s_0\le1.695\theta`$이다. 두 그래프가 기본 영역에서 벗어날 수 있는 방향은 아래쪽뿐이다. 그때는 $`x>X_c`$여서 (3)으로 수직선 전체에 $`\Re g'>0`$이다. 각 단계의 입력 허수부가 0 이하이고 출력은 $`\theta`$ 이하이므로 두 경계는 계속 성립한다. $`X`$의 띠에서 $`g`$의 가지는 $`|t|\le3`$이면 2절의 중앙부에 속하고 그 밖에서는 (3)을 쓴다.

$`\Phi=g+i\theta,\ \Psi=\Phi^{-1}`$로 쓰자. $`|t|\ge r_c`$에서는
```math
 |\Psi(u)-(u-i\theta+\operatorname{sgn}(t)\ell)|<.011\theta^2 .
```
괄호를 중심으로 한 해당 원판에서 $`z\mapsto u-i\theta-(g(z)-z)`$에 (3)을 쓰면 자기 자신 안으로 가는 수축이다. $`Y_1`$ 띠의 원상과도 일치한다. 실수부의 부호는 $`\Re\sigma'>0`$과 대칭성에 의해 보존되고 (4)로 실수부 절댓값 3 이하의 원상은 배제된다. 나머지에서 (3)에 의해 실수부 절댓값이 커지는 방향으로 되돌아가므로 그 원판에 속한다.

$`d_1(u)=s-s_0(t)`$라 놓으면
```math
 .149\theta^2<|\Re\Psi(u)|-|t|<.195\theta^2,\qquad
 .925\theta<d_1(u)-d_1(\Psi(u))<1.075\theta .
```
두 번째 식은 $`|s_0'|<.072\theta^2`$에서 나온다. $`0\le s\le\theta`$에서 $`d_1>-.10\theta`$인 동안 반복한다. [극한 식별 부록 1절](../WeldingLimit.md)의 열린 덮개에 쓰인 두 경계를 $`-.05\theta,-.15\theta`$로 바꾼다. 한 번 이상 이동하면 마지막 높이는 $`s_0`$ 아래 $`.05\theta`$와 $`1.225\theta`$ 사이에 놓인다. $`1.225\theta<\pi/1.495`$이므로 $`Y_1`$ 띠 안에 여유가 있다. 이동이 필요 없는 점은 아래쪽으로 $`1.5`$ 이상의 여유를 가진다. 두 띠의 겹침 폭도 양 끝에서 $`3\pi/1.495-2\pi>0`$ 이상이다. 따라서 같은 방식으로 정칙 연장이 얻어진다.

반복 횟수 $`n`$과 마지막 실수부에 대해
```math
 n\le .072\theta |t|/.925+O(1),\qquad
 |\Re u_n|\le1.06|t|+O(1)
```
이다. (3)에서 되돌릴 때 곱하는 도함수들의 곱이 유계이며 $`\Re\beta\ge.75`$로부터 $`|\Re v|\le1.4|\Re u_n|+O(1)`$이다. 원래처럼 연장된 벡터장은 $`O(e^{1.5|t|})`$로 제어된다. 한편 $`\nu>3`$이어서 두 끝의 음의 로랑 계수가 모두 사라진다.

[주로그의 리프트 §3](Lift.md)에서는 실수 기준점의 선택과 정규화를 따로 설명한다. 한 가지 더 바꿀 점은 $`m\ge1`$일 수 있다는 것이다. [극한 식별 부록 3절](../WeldingLimit.md)의 원통을 만들 때는 $`g'>0`$이면 충분하다. 구면의 세 번째 기준점은 $`(m+R)/2`$를 택한다. 이렇게 얻은 아벨 함수는 기본 영역에서 단사이고 정수 평행이동한 상이 평면을 덮는다. 이 기준점에서 0으로 맞추면 [Trappmann–Kouznetsov의 기준 1과 정리 1](https://arxiv.org/pdf/1006.3981#page=5)에 의해 유일하다. 여기서 크네저 해는 이 단사성과 평행이동 조건으로 정한다. [같은 논문 정리 5](https://arxiv.org/pdf/1006.3981#page=11)는 기준점을 1로 쓰지만 $`m>1`$이면 1이 기본 영역 밖이다. 이때도 논문의 크네저 구성을 식별하는 단사성과 덮개 조건은 상수 이동에 보존된다. 실축으로 연장한 후 $`\alpha(1)=0`$으로 맞춘다. 실제로 $`f(m)=R`$이고 $`f(x)-x`$의 $`[0,m]`$에서의 최솟값이 양수다. 따라서 유한 번의 전진 반복으로 $`[m,R]`$에 이르며 $`\alpha(x)=\alpha(f(x))-1`$로 이어진다. 양 끝의 표현은 접합식에 의해 근방에서 일치한다. $`X`$의 상이 $`[0,m]`$을 포함하므로 $`\alpha'h`$가 일정하다는 결론도 이 구간 전체로 이어진다.

마지막으로 [주 논증 5절](../Welding.md)에서 $`\Delta=\Lambda/\beta=u_0+i\delta`$에 의존하던 수치 경계를 없앤다. $`u_0>0,\ 0<\delta<\pi`$이고
```math
 (\nu-1)(u_0^2+\delta^2)=2\pi\delta,\qquad
 \nu>3,\quad\delta\ge\theta,\quad u_0<\theta^2/2 .
```
앞의 관계는 직접 전개로 얻는다. 나머지는 $`\ell<.184\theta^2,\ |\beta|^2>1/2`$와 $`\delta=(\theta D-\ell^2)2\pi/(D^2+\ell^2)`$에서 나온다. 따라서 $`\cos\delta<e^{-u_0}`$이다. 주 논증의 푸리에 비 $`H(s)`$에 대해 $`s\ge0`$이거나 $`q=e^{-u_0-\delta s}\ge1`$인 경우 분자의 분해로 양수다. $`q=1`$이면 $`\delta-u_0s=2\pi/(\nu-1)\in(0,\pi)`$도 쓴다. 나머지 $`s<0,\ q<1`$에서는
```math
 \delta<\delta-u_0s<2\pi/(\nu-1)<\pi,\qquad
 \cos(\delta-u_0s)<q<1
```
이므로 양수다. $`s\to\pm\infty`$에서 $`H(s)\to1`$이므로 양의 공통 하한을 갖는다. 이 부분은 [더 넓은 범위의 Lean 정리](../../TetrationEnergy/Single/General/Sector.lean)로도 확인했다.

따라서 [주 논증 2–6절](../Welding.md)의 $`0.03`$을 $`\epsilon`$으로, $`1/50`$을 위의 양의 하한으로 바꿀 수 있다. $`d<1`$이므로 경계의 제곱적분 추정도 그대로 성립한다. 이에 따라 $`\kappa^k|[z^k]P_k|`$가 유계이고, 실제 최소해와 같은 에너지 상한을 갖는 함수열이 모두 정리의 결론을 만족한다. $`\square`$
