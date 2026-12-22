# 고정점의 실수부가 음수인 경우까지

[작은 각도의 증명](Sector.md) · [닫힌 구간 검산](../../checks/sector_above.py) · [극한 식별](Lift.md) · [최소해 복원](VerticalCut.md)

**정리.** $`\pi/2\le\theta\le1.73`$이고 $`a=\exp((\theta/\sin\theta)e^{-\theta\cot\theta})`$이면, [주 논증](../Welding.md)의 단일 차수 최소해 $`G_k`$는 $`[0,1]`$에서 크네저 속도 $`\alpha'(0)/\alpha'`$로 균등수렴한다. 각 고정 차수의 도함수에도, 정규화와 접합을 만족하고 그 에너지가 최솟값의 고정 배수 이내인 함수열에도 성립한다. 밑은 하나씩 고정한다. 이 글은 해석적 증명과 구간 산술을 사용한다.

이제 $`m=\Re P\le0,\ R=|P|\le1`$이다. 기본 띠에서 정규화할 점을 바꾸고, 세 띠의 순서만 증명한다. 다항식의 경계 추정 다음에 수직선을 따라 실수 보간 오차를 적분하므로 $`\kappa>|P-1|`$ 같은 거리 조건은 필요 없다.

## 1. 기본 띠

[작은 각도의 증명 §§1–3](Sector.md)에서 $`D=2\pi-\theta,\ \beta=(D+i\ell)/(2\pi),\ h_0=-\log|\beta|,\ A=1-\theta\cot\theta,\ j=\log(\tan(\theta/2)/(\theta/2))`$ 등의 기호를 이어 쓴다. 다음과 같이 정한다.
```math
 v_0=.174 A,\qquad C=\frac{1.46 A}{4\pi}\sin v_0+\frac j\pi\tan v_0,\qquad
 b=e^{h_0-j/2-C}\cos v_0,\quad B=e^{h_0+j/2+C},
```
```math
 V=\ell/D+\frac{\pi A}{36\sqrt3\,b},\quad M=V/\cos V,\quad d_*=e^{h_0}.
```
검산기에 쓰는 경계들은 다음과 같다.
```math
 \begin{gathered}
 A<1.28,\quad .45<\ell<.562,\quad j<.306,\quad d_*>1.326,\quad e^{h_0+C}<1.46,\\
 b>1.08,\quad B<1.686,\quad M<.186,\quad(\pi-\theta)B<\pi,\qquad
 \nu>3,\quad\pi/2<\delta=\Im(\Lambda/\beta)<\pi .
 \end{gathered} \tag{1}
```
$`\Lambda=\ell+i\theta,\ \nu=2\pi\theta/|\Lambda|^2`$이다.

기본 띠 $`\theta\le\Im u\le2\pi`$에서 [주기 코시 적분](../WeldingGeometry.md)으로 $`\chi(i\pi)=i\pi,\ \chi(t+2\pi i)=\chi(g(t)+i\theta)+2\pi i`$인 좌표를 만든다. 실제로
```math
 \frac{1.46}{4\pi}+\frac{\pi}{36\sqrt3\, b}<.174,\qquad
 \frac{1.46 A}{4\pi}+\frac{1.46 j}{\pi b}<.29 .
```
왼쪽 부등식은 $`|\Im U|\le v_0`$의 보존을, 오른쪽은 수축을 준다. 실수부는 $`h_0-J(t)/2`$에서 $`C`$ 이내다. 여기서 $`J=-\log g'`$는 실수선 위의 함수다. 따라서 $`\sigma=\chi^{-1}`$의 기본 영역은 $`\tau(x)\le\eta\le\tau(x)+2\pi,\ v=x+i\eta`$이고, $`b\le\Re\chi'\le|\chi'|\le B`$다. [작은 각도의 증명 (5)](Sector.md)와 같은 짝짓기로 $`t,x\ge0`$이면
```math
 0\le\arg\chi'(t+is)\le V,\qquad 0\le\tau'(x)\le M.
```
여기서 $`V`$의 첫 항은 $`|\arg\beta|=\arctan(\ell/D)\le\ell/D`$에서 나온다. 나머지 적분에는 $`\|J'\|_\infty\le A/(6\sqrt3)`$와
```math
 \int_{\mathbb R}-\log(1-e^{-b|t-x|})\,dt=\frac{2}{b}\sum_{n=1}^\infty n^{-2}=\frac{\pi^2}{3b}
```
를 쓴다. $`1/(2\pi)`$를 곱하면 둘째 항을 얻는다.

$`d(s)=\chi'(is)>0`$는 감소하고, $`h=\tau(0)`$에 대해
```math
 d(\pi)\ge d_*,\qquad d(2\pi)\ge e^{h_0-j/2},\qquad
 0<h_-=\pi\Big(d_*-\frac{e^{j/2}-1}{j/2}\Big)\le h\le h_+=\pi\theta/D.
 \tag{2}
```
실제로 $`h=\pi-\int_\theta^\pi d>0`$이고 [작은 각도의 증명 §3](Sector.md)의 $`\Phi_X`$ 식에서 두 도함수 하한과 $`h_-`$가 나온다. $`h_+`$는 $`\int_\theta^{2\pi}d=2\pi`$와 감소성으로 얻는다.

## 2. 이동 함수와 축의 정규화

$`g(u)=\log(\sin(\theta p)/\sin(\theta(1-p)))`$, $`p=e^u/(1+e^u)`$, $`I(t,s)=\Im g(t+is)`$로 쓴다. $`0\le t\le3,\ |s|\le1.79+.186t`$이면
```math
 1/|p(1-p)|=2(\cosh t+\cos s)
 \ge2(1+\cos1.79)+t^2-.372t>1.53 .
```
따라서 [사인 곱 (2)](Sector.md)에서 $`|\arg g'|<1`$이다. $`t\ge3`$이면 모든 $`s`$에서
```math
 |g(u)-u+\ell|,\quad |g'(u)-1|,\quad |1/g'(u)-1|
 \ \le1.22 A e^{-t},\qquad |\Re(g(u)-u)|<.64 .                   \tag{3}
```
이는 $`A e^{-t}/((1-e^{-t})^2-A e^{-t})`$로 도함수 오차를 제어한 뒤 수평 적분한 것이다. 대칭으로 왼쪽도 같다. 두 경우 모두 $`0<s<\pi`$이면 $`I`$는 $`s`$에 관해 증가하고 $`t`$에 관해서도 증가하며 $`0<I(t,s)\le s`$, $`\Re g(t+is)\le g(t)\le t`$다. 앞의 중앙 영역이 $`t`$가 클수록 넓어지므로 오른쪽 수평 적분이 가능하다. 또한 $`|s|\le1.79`$이면 수평 적분으로 $`\Re g(t+is)\ge0`$이다.
```math
 I(0,\theta)\ge\theta\exp\!\left(-\frac{A\tan(\theta/2)}{2\theta}\right)>1 .
```
따라서 $`|\Im u|\le\theta`$ 위의 $`g`$는 단사이고 상이 $`|\Im u|\le1`$을 포함한다.

$`J_0(u)=m-iY\tanh(u/2)`$라 하자. $`z_0=2\theta-\pi\ge0`$이면 $`J_0(iz_0)=0`$이다. $`I_*=I(0,z_0)`$로 놓으면 $`J_0(i(\theta+I_*))=1`$이며 $`\theta\le\theta+I_*<\pi`$다. 따라서
```math
 G=\int_\theta^{\theta+I_*}d(s)\,ds,\qquad T=(\pi+h+G)/2,\qquad
 W=T-h
```
로 정한다. $`\chi(i(\theta+I_*))=i(2T-\pi)`$이고 $`0<T<\pi`$다. $`d_* I_*\le G\le B I_*`$에서
```math
 1.04<W_-=(\pi-h_++d_* I_*)/2\le W\le W_+=(\pi-h_-+B I_*)/2<1.32,\quad
 W_+/d_*<1,\qquad W_->3.5 M B .                                   \tag{4}
```

$`\eta=T+j'\pi`$에 대응하는 $`\sigma(v)=t+i s_{j'}(t)`$를 우선 기본 영역에서 정의한다. $`s_{j'}'=-\tan\arg\chi'\in[-M,0]`$이다. $`a_1(t)=2\pi-s_1(t)`$로 두면
```math
 \begin{split}
 0<s_0(0)-\theta&\le W/d_*<1,\\
 1.41<a_-=\tfrac\pi2(1-B I_*/(\pi+h_-))&\le a_1(0)
 \le a_+=(\pi-W_-)/e^{h_0-j/2}<1.79 .                              \tag{5}
 \end{split}
```
실제로 $`T=\int_\pi^{s_1(0)}d`$, $`\pi+h=\int_\pi^{2\pi}d`$이며 감소성으로 $`s_1(0)-\pi\le\pi T/(\pi+h)`$다. 또 $`\int_{s_1(0)}^{2\pi}d=\pi-W`$이다.

## 3. 기본 띠 도함수의 하한

$`K(t,s)=\log|\chi'(t+is)|,\ \epsilon=10^{-4}`$로 둔다. 모든 $`t`$에서
```math
 \begin{split}
 K(t,s)&\ge h_0-\epsilon-\frac j2\frac{s-\theta}{D},\\
 K(t,s)&\ge h_0-\epsilon-.2 e^{-.4t}
          \frac{\sin(.4(s-\theta))}{\sin(.4 D)} .                    \tag{6}
 \end{split}
```
위 경계의 매개화를 $`\gamma(t)=X_t+i(\tau(X_t)+2\pi)`$라 쓰자. [기하 부록 §2](../WeldingGeometry.md)의 고정점 식에서 $`x\ge0`$에 대해 $`\Re U(x)-(h_0-J(x)/2)`$는 $`t>0`$에서 $`-J'(t)/(2\pi)`$에 다음 식을 곱해 적분한 것이다. $`F_X(y)=y/2+\arg(1-e^{-X-iy})=\Phi_X(y)/2`$, $`y=|\tau(X_t)-\tau(X_x)|`$라 쓰면
```math
 \begin{cases}
 F_{X_t-X_x}(y)+F_{X_t+X_x}(y)&t>x,\\
 F_{X_x-X_t}(y)-F_{X_x+X_t}(y)&t<x .
 \end{cases}
```
이는 $`t,-t`$를 짝지은 결과다. $`F_X(0)=0`$, $`F_X`$는 $`y`$에 관해 증가하므로 첫 줄은 음이 아니다. 둘째 줄은 $`y\le\pi`$일 때 음이 아니다. 이때 $`\sin y\ge0`$이고 편각은 $`X`$가 증가할수록 감소하기 때문이다. $`y>\pi`$이면 $`X_x-X_t\ge y/M>\pi/.186`$이므로 둘째 줄은 $`-2\arcsin(e^{-\pi/.186})`$ 이상이다. $`\int_0^\infty -J'=j`$이므로 $`\Re U\ge h_0-J/2-\epsilon`$이다.

아래 경계의 대응점에서는 $`J`$가 더해진다. 따라서 아래에서 $`K\ge h_0-\epsilon`$, 위에서 $`K\ge h_0-\epsilon-J(t)/2`$다. 또 $`K\to h_0`$이고
```math
 e^{.4t}J(t)/2\le A e^{.4t}/(8\cosh^2(t/2))
 \le A(1-.16)(7/3)^{.4}/8<.2 .
```
두 조화함수를 각각 비교하면 (6)이 나온다. 음의 $`t`$에서도 사인 비는 음이 아니므로 잘라낸 영역의 수직 변에서 최대원리를 쓸 수 있다. 특히
```math
 \theta\le s\le2\pi-a_-\quad\Longrightarrow\quad
 \Re\chi'\ge e^{h_0-\epsilon-j(D-a_-)/(2D)}\cos V>1.21 .             \tag{7}
```

## 4. 세 띠의 연장

$`x=\Re v\ge0`$만 살핀다. $`T-\pi\le\eta\le T+2\pi`$까지 다음 식으로 연장한다.
```math
 \sigma(v)=
 \begin{cases}
 2\pi i+g^{-1}(\sigma(v-2\pi i)-i\theta)&\eta>\tau(x)+2\pi,\\
 i\theta+g(\sigma(v+2\pi i)-2\pi i)&\eta<\tau(x).
 \end{cases}                                                       \tag{8}
```
아래로 가는 식은 필요할 때 반복한다. 경계에서는 원래 함수와 일치한다.

* 위로 가는 경우 한 번 내리면 기본 영역이다. 역함수 입력의 허수부는 $`0`$ 이상이고 $`s_0(0)-\theta<1`$ 이하다. 기본 영역에서 $`\Im\sigma`$가 높이에 관해 증가하고 같은 높이에서 실수부가 증가하면 감소하기 때문이다. 따라서 $`|\arg g'|<1`$인 역함수를 사용한다.
* 한 번 아래로 가는 경우 $`g`$의 입력을 $`t'+is'`$라 하자. $`t'\le3`$이면 $`T+\pi`$ 높이의 기본 그래프가 $`t'`$에서 존재한다. 아래 경계에서의 높이가 $`h+MB t'<T`$ 이하이고, 위는 $`h+2\pi>T+\pi`$ 이상이기 때문이다. $`\Im\chi(t'+is)`$가 $`s`$에 관해 증가하고, 내려오기 전 높이가 $`T+\pi`$ 이상이므로 $`-a_1(t')\le s'\le0`$이다. (5)와 기울기 경계로 중앙 영역에 든다. $`t'\ge3`$에서는 (3)을 쓴다.
* 두 번 이상 아래로 가려면 $`\tau(x)>T+\pi`$이므로 $`x>(\pi+1.04)/.186>22`$다. 횟수는 $`N=1.5+.186x/(2\pi)`$ 이하다. 기본 영역의 실수부는 $`x/B`$ 이상이고 각 단계의 실수부는 $`t'\ge t_*:=x/B-.64 N>11.5`$이다. 따라서 모든 도함수의 곱과 그 역수는 각각 1에서 $`\exp(1.22 A N e^{-t_*})-1<.001`$ 이내다. $`Ne^{-t_*}`$는 여기서 감소하며 0으로 간다.

각 경우에 $`\Re\sigma'>0`$이다. 끝의 도함수는 왼쪽에서 $`\beta`$, 오른쪽에서 $`\bar\beta`$로 균일하게 수렴한다. 모든 수평선에서 $`t`$가 실수 전체를 훑으며 고정한 $`t`$에서 $`\partial s/\partial\eta=1/\Re(1/\sigma')>0`$이므로 전체에서 단사다.

목표는 네 그래프의 순서
```math
 s_1-2\pi<s_{-1}<s_2-2\pi<s_0<s_1 .                                \tag{9}
```
$`t\ge0`$에서 $`B_1=s_{-1},\ C_1=s_2-2\pi`$로 쓴다.

### 중앙부 $`0\le t\le3.5`$

이때 $`s_0,s_1`$은 기본 영역 안에 있다. $`s_2`$는 위로, $`s_{-1}`$은 아래로 한 번 연장해 얻는다. 실제로 $`\tau(x)=T`$인 점에서 기본 영역 위아래 끝의 실수부가 모두 $`x/B\ge W/(MB)>3.5`$이고, 두 번 이상 내려간 점의 실수부는 $`11.5`$보다 크다. $`\tau(x)=T+\pi`$에서의 위아래 실수부도 $`3.5`$보다 크다. $`\Re\sigma'>0`$을 사용했다. 따라서 $`0<C_1<\theta<s_0`$이며
```math
 t+iB_1=i\theta+g(t_1-i a_1(t_1)),\qquad
 t_0=\Re g(t+iC_1),\qquad s_0(t_0)=\theta+I(t,C_1).
 \tag{10}
```
$`0\le t_0\le t\le t_1\le\max(3,t+.64)`$다. 여기서 $`t_1`$은 같은 $`x`$에서 $`s_1`$ 위의 실수부다. $`t_1`$까지 $`s_1`$이 기본 영역에 있고 $`a_1(t_1)\le1.79+.186\cdot4.14<\pi`$이므로 §2를 쓸 수 있다. 따라서
```math
 B_1=\theta-I(t_1,a_1(t_1))\ge\theta-a_1(t_1)
 \ge\theta-a_1(t)-.186\cdot3>-a_1(t).
```

$`B_1\ge C_1`$이라 가정한다. $`t_1\le2.15`$일 때는 다음 한 개의 이변수 부등식을 쓴다.
```math
 0<\theta-I(y,a_-),\qquad
 I(y,\theta-I(y,a_-))< W_-/B-M g(g(y))
 \quad(0\le y\le2.15).                                             \tag{11}
```
$`C_1\le B_1\le\theta-I(t_1,a_-)`$, $`t_0\le g(t)\le g(g(t_1))`$이므로
```math
 I(t,C_1)\le I(t_1,\theta-I(t_1,a_-))
 < W_-/B-M t_0\le s_0(t_0)-\theta .
```
마지막은 $`t_0+i\theta`$에서 수직 적분한 것이다. (10)과 모순이다.

$`t_1\ge2.15`$이면 실수부가 $`t_1`$ 이상인 반평면에서
```math
 |g'-1|\le\frac{1.28 e^{-t}}{1-3.28e^{-t}},\qquad
 a_1(t_1)-I(t_1,a_1(t_1))
 \le-\frac{1.28}{3.28}\log(1-3.28e^{-2.15})<.19 .
```
첫 식은 사인 곱에서, 둘째는 오른쪽 수평 적분에서 따른다. $`I(t,C_1)\le C_1\le B_1`$이므로
```math
 s_1(t_1)-s_0(t_0)\ge2\pi-2\theta-.19>\pi/1.21 .
```
한편 $`s_1(t_1)\le s_1(t_0)`$이고 (7)을 $`t_0`$에서 적분하면 $`s_1(t_0)-s_0(t_0)\le\pi/1.21`$이다. 따라서 중앙부에서는 (9)가 성립한다.

### 양 끝 $`t\ge3.5`$

한 번 위로 연장하면 $`1/\sigma'`$에는 출력의 실수부 $`t`$에서 평가한 $`g'`$가 곱해진다. (3)에서 1과의 거리는 .048 미만이다. 한 번 아래로 연장하면 입력의 실수부는 $`t`$ 이상이다. 입력 실수부가 3 이하라면 §2에서 출력 실수부가 3 이하이므로 불가능하고, 3 이상이면 (3)과 $`\ell>.45`$를 쓴다. 다시 (3)을 적용하면 입력 실수부는 $`t+.4`$ 이상이다. 이때 곱해지는 $`1/g'`$는 1과의 거리가 .032 미만이다. 여러 번 내리면 앞의 .001 경계가 있다. 따라서
```math
 \Re(1/\sigma')\ge b(1-.048/\cos V)>1 .
```
따라서 $`2\pi`$ 높이 차이는 $`s`$에서 $`2\pi`$ 미만으로 줄어들어 (9)의 바깥 부등식들이 성립한다.

$`T\le\eta\le T+\pi`$에서는 기본 영역 또는 아래로의 연장만 필요하다. 기본 영역에서 시작한 실수부는 $`t`$ 이상이다. (6) 둘째 식과 $`\sin(.4D)>.94`$에서
```math
 \Re(1/\sigma')\ge
 1.326\exp(-.0001-.2 e^{-1.4}/.94)(\cos(.186)-.033)>1.18 .
```
따라서 $`s_1(t)-s_0(t)\le\pi/1.18`$이다. 이 두 그래프의 기울기는 .034 이하다. 기본 영역의 기울기가 0 이하이며 곱의 편각이 $`\arcsin(.033)`$ 이하이기 때문이다. $`0\le t\le3.5`$에서도 이 기울기 상한은 성립한다.

이제 $`B_1=C_1`$인 점을 가정한다. 이때 $`v_{-1}=\sigma^{-1}(t+i B_1)`$에서 $`2\pi i`$ 위로 이동한 상의 실수부를 $`t_1`$로, $`v_2=\sigma^{-1}(t+i s_2)`$에서 $`2\pi i`$ 아래로 이동한 상의 실수부를 $`t_0`$로 정한다. (8)에 의해
```math
 t+iB_1=i\theta+g(t_1+i(s_1(t_1)-2\pi)),\qquad
 t_0+i s_0(t_0)=i\theta+g(t+iC_1).
```
$`v_{-1}`$은 아래쪽에 있고 $`v_2`$에서 한 칸 내린 점의 높이는 $`T<\tau(x)+2\pi`$이므로, 경계 위치에 따라 (8)의 첫째 또는 둘째 식을 쓸 수 있다. (3)으로 $`t\le t_1\le t+.61,\ t-.61\le t_0\le t`$이고 두 식의 허수부 오차는 각각 .032, .048 미만이다. 이에 따라
```math
 2\pi-2\theta-.081<s_1(t_1)-s_0(t_0)
 \le\pi/1.18+.034\cdot1.23<2\pi-2\theta-.081 .
```
모순이므로 중앙부의 엄격한 순서가 모든 $`t`$로 이어진다.

## 5. 다항식 추정과 최소해

$`w=\cos T-i\sin T\tanh(v/2)`$로 두고 [기하 부록 §§5–6](../WeldingGeometry.md)의 세 사상을 $`J_0(\sigma(v))`$로 정한다. $`T<\eta<T+\pi`$가 외부 $`Z`$, $`T+\pi<\eta<T+2\pi`$가 내부 $`X`$, $`T-\pi<\eta<T`$가 내부 $`Y_1`$이다. (9)로 각 사상은 단사이고
```math
 U=X(\mathbb D)\cup Y_1(\mathbb D)
   =\{J_0(t+is):s_1(t)-2\pi<s<s_0(t)\}
```
이다. $`Z`$는 여집합의 내부에 대응한다. $`s_1(0)>\pi,\ s_0(0)<\pi`$이므로 $`Z`$만 무한대에서 극을 갖고 $`Z(w)=\kappa w+O(1),\ \kappa=Yd(\pi)/\sin T>0`$이다. (8)에서 $`Y_1=f(X)`$이고 $`w=0`$일 때 $`v=i(2T-\pi)`$에서는 $`Y_1(0)=1`$, $`v=i(2T+\pi)`$에서는 $`X(0)=J_0(i(2\pi+z_0))=0`$이다. $`U`$가 실축에서 구간을 이루므로 $`[0,1]\subset U`$다. 두 사상의 반대쪽 원호들은 두 끝점을 빼면 $`U`$의 내부에 있다.

왼쪽 끝에서 $`\sigma'(v)\to\beta`$이므로 $`\sigma(v)=\beta v+o(|\Re v|)`$이다. [기하 부록 §6](../WeldingGeometry.md)의 제거 가능한 특이점 논증을 적용하면 $`d=\Re\beta\in(1/2,1)`$로 같은 끝 전개가 나온다. 따라서 [주로그의 리프트](Lift.md)에서
```math
 U_X(\zeta)=\sigma(\zeta+i(T+\pi))-2\pi i,\qquad
 U_{Y_1}(\zeta)=\sigma(\zeta+i(T-\pi))
```
를 쓸 수 있다. 왼쪽 끝에서 차이는 $`\Lambda`$로 가며 오른쪽은 대칭이다. $`p_0,p_1,p_2,p_3`$은 (9)의 첫 네 항이다. 그 글의 $`A=1`$과 $`\nu-1>2`$에서 정칙인 극한 벡터장은 크네저 속도의 상수배다.

[주 논증 §5](../Welding.md)에서 두 이동량의 끝 오차와 그 일차 도함수는 $`O(e^x)`$다. [작은 각도의 증명 §5 식 (11)](SmallAngle.md)처럼 $`u=e^\zeta`$에서 정칙인 보정 $`\psi(u)=u+O(u^2)`$를 쓰면, 두 오차는 $`\log(\psi^{-1}(e^{\pm\Delta}\psi(u))/(e^{\pm\Delta}u))`$로 표시된다. 이 식은 원점에서 0인 정칙함수다. 다항식 하나를 양쪽에 쓰면 이동점에서 두 값이 일치한다. $`\Delta=u_0+i\delta`$에 대한 푸리에 비의 양의 하한도 성립한다. 특히 $`s<0,\ q=e^{-u_0-\delta s}\le1`$이면
$`\pi/2<\delta<\delta-u_0s\le 2\pi/(\nu-1)<\pi`$여서 코사인이 음수다. 나머지 주파수에서는 [작은 각도의 증명 §6](Sector.md)과 같은 분해를 쓴다. 따라서 [최소해 복원 §2](VerticalCut.md)의 (6)이 $`\lambda=0`$에서 성립한다. 이 추정은 모든 차수의 다항식에 적용되며, $`n`$은 접합 횟수다. 같은 글 §§3–5에 따라 $`P_k`$의 수렴이 최소해와 근사 최소해까지 이어진다. $`\square`$

**구간 검산.** [검산기](../../checks/sector_above.py)는 (1), (2), (4), (5), (7)과 §2의 역함수 폭, (11) 및 사용한 수치 여유를 확인한다. $`\theta p=u+iv,\ \theta(1-p)=u'-iv`$로 두면
```math
 I(t,s)=\arctan(\cot u\tanh v)+\arctan(\cot u'\tanh v).
```
사용한 닫힌 상자마다 $`0<u,u'<\pi`$인지 확인하므로 두 사인의 실수부가 양수다. 각도 변수는 1,024개와 2,048개, (11)의 직사각형은 $`128^2,256^2`$개로 각각 덮어 128비트와 192비트 구간 산술로 확인했다. 양 끝과 상자 사이의 경계가 모두 포함된다. 밑의 상한은 $`a(1.73)=10.10646872792780\ldots`$이다.
