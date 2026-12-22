# 각도를 분할하지 않고 얻는 단일 차수 수렴 정리

**정리.** $`e^{1/e}<a\le e^{\pi/2}`$를 고정하고 $`L=\log a,\ f(z)=e^{Lz}`$라 하자. $`G\in H^k([0,1];\mathbb R)`$의 양 끝에서 $`k-1`$차까지의 테일러 다항식을 $`T_0,T_1`$이라 쓴다. 허용 조건은
```math
 G(0)=1,\qquad T_1(f(x))-f'(x)T_0(x)=O(x^k)\quad(x\to0)
```
이다. $`\|G^{(k)}\|_2`$를 최소로 하는 허용 함수를 $`G_k`$라 하자. 고정된 $`C_*\ge1`$에 대해 $`\|G^{(k)}\|_2^2\le C_*\|G_k^{(k)}\|_2^2`$인 허용 함수들은 $`k\to\infty`$일 때 각 고정 차수의 도함수까지 $`[0,1]`$에서 크네저 속도 $`\alpha'(0)/\alpha'`$로 균등수렴한다. $`\alpha`$는 $`\alpha(1)=0`$인 크네저 아벨 함수다.

[연속 밑 정리](Sector.md)의 사인 곱과 접합 좌표를 함께 쓴다. 여기서는 네 경계의 순서를 두 쌍의 대응점으로 증명한다. 그러면 [주로그의 리프트](Lift.md)와 [수직 절단선](VerticalCut.md)을 적용할 수 있어, 겹침 영역에서 거리를 추정하거나 외부 적분 경로를 구성할 필요가 없다. 아래에서 인용하는 Lean 정리는 각도와 실수 부등식에 관한 것이다. 전체 증명은 수기 논증이다.

## 1. 직각에서 정하는 상수

[각도 정리의 `root_angle_log_iff`](../../TetrationEnergy/Single/General/AngleRoot.lean)에 의해
```math
 0<\theta\le c:=\pi/2,\quad
 L=\frac{\theta}{\sin\theta}e^{-\theta\cot\theta},\quad
 P=m+iY=e^{\theta\cot\theta+i\theta}
```
로 쓸 수 있다. $`P`$는 위쪽 주 고정점이다. 다음 기호를 쓴다.
```math
 \ell=\log\frac{\theta}{\sin\theta},\quad
 A=1-\theta\cot\theta,\quad j=\log\frac{\tan(\theta/2)}{\theta/2},
 \quad D=2\pi-\theta,\quad \Lambda=\ell+i\theta,\quad
 \beta=\frac{D+i\ell}{2\pi}.
```

먼저
```math
 \frac13\le\frac A{\theta^2}\le\frac4{\pi^2}<.406,\qquad
 \frac16\le\frac\ell{\theta^2}\le\frac{4\log(\pi/2)}{\pi^2}<.184,\qquad
 \frac1{12}\le\frac j{\theta^2}\le\frac{4\log(4/\pi)}{\pi^2}<.098 . \tag{1}
```
각도 변수를 $`t`$로 쓰자. $`A(t)/t^2`$를 미분한 뒤 양의 분모 $`t^3\sin^2t`$를 곱하면 $`Q=t^2+t\sin t\cos t-2\sin^2t`$가 된다. $`Q(0)=Q'(0)=0`$이고 $`Q''=4\sin t(\sin t-t\cos t)>0`$이다. $`\ell'(t)/t=A(t)/t^2`$이므로 $`\ell(t)/t^2`$도 증가한다. 이는 $`F(0)=0,\ F'(t)=t u(t)`$이면 $`F(t)/t^2=\int_0^1 y u(ty)\,dy`$인 까닭이다. 같은 논리를 $`(e^\ell-1)/t^2`$에 적용할 때는 $`u=e^{\ell(t)} A(t)/t^2`$를 쓴다. 이제 $`j(t)=\ell(t)-2\ell(t/2)`$, $`j'(t)/t=(e^\ell-1)/t^2`$로 마지막 증가성을 얻는다. 원점 극한은 사인과 코사인의 전개에서 나온다. [Growth.lean](../../TetrationEnergy/Single/General/Growth.lean)의 `A_sq_bounds`, `ell_sq_bounds`, `j_sq_bounds`와 이름이 `_sq_endpoint_lt`로 끝나는 세 정리가 (1)을 증명한다. 또 $`\cos\theta\ge0`$이므로 $`A\le1`$이고, (1)에서 $`j<.242,\ \ell<.455`$다.

**고정된 수의 비교.** 이 글의 소수 표기는 모두 유리수를 뜻한다. $`3.14159<\pi<3.14160,\ \sqrt3>1.732`$와 $`E_n(y)=\sum_{i=0}^n y^i/i!`$에 대한 다음 부등식으로 모든 수치 비교를 확인할 수 있다.
```math
 E_8(y)\le e^y\le E_4(y)+\frac{y^5}{120(1-y/6)}
 \qquad(0\le y<6)
```
오른쪽은 5차항부터 공비 $`y/6`$인 등비급수로 감싼 값이다. 예를 들어 $`e^{.452}>\pi/2,\ e^{.2417}>4/\pi`$이고, 뒤에서 쓸 값은
```math
\begin{gathered}
 e^{.033}<1.034,\quad e^{.154}<1.167,\quad e^{.322}<1.38,\quad e^{1/\pi}<1.375,\\
 e^{-1.5}<.224,\quad e^{-3}<.05,\quad e^{-12/\pi}<.0224 .
\end{gathered}
```

## 2. 기본 띠의 기울기와 높이

[Sector §1](Sector.md)의 기호를 따른다.
```math
\begin{gathered}
 h_0=-\log|\beta|,\quad v_0=.17A,\quad
 C=\frac{1.4A}{4\pi}\sin v_0+\frac j\pi\tan v_0,\\
 b=e^{h_0-j/2-C}\cos v_0,\quad B=e^{h_0+j/2+C},\quad
 V=\ell/D+\frac{\pi A}{36\sqrt3\,b},\quad M=V/\cos V .
\end{gathered}
```
$`q=1-.17^2/2`$라 두자. $`\cos v_0\ge q,\ -\log z\le(1-z)/z`$로부터
```math
 \frac C{\theta^4}\le
 \frac{1.4\cdot.17\cdot.406^2}{4\pi}+\frac{.098\cdot.17\cdot.406}{q\pi}<.00532,\qquad
 \frac{-\log\cos v_0}{\theta^4}\le\frac{.17^2\cdot.406^2}{2q}<.00242 .
```
또 $`h_0=\log(2\pi/D)-\tfrac12\log(1+\ell^2/D^2)`$이다. 첫 로그를 이차항까지 아래에서 잡고 $`D\ge3c`$를 쓰면
```math
 \frac{\log b}{\theta}\ge
 \frac1{2\pi}+\left(\frac1{8\pi^2}-.049\right)c
 -\left(\frac{.184^2}{2(3c)^2}+.00532+.00242\right)c^3>.068 .
```
한편 $`De^{h_0}\le2\pi,\ C<.033,\ j/2+C<.154`$이므로
```math
 e^{h_0+C}<1.4,\quad 1+.068\theta<b\le B<1.56,\qquad
 \pi/(DB)>.428,\qquad (\pi-\theta)B<\pi . \tag{2}
```
마지막에는 $`\log[D/(2(\pi-\theta))]\ge\theta/D>.049\theta^2+.00532\theta^4`$를 썼다.

$`E=(B/b-1)/2,\ E_1=E/(1+E)`$라 쓰자. $`\log(B/b)\le(.098+.01306c^2)\theta^2<.1304\theta^2<.322`$에서 $`B/b<1.38,\ E_1<.16`$이다. 지수함수의 볼록성으로 $`y\ge0`$에서 $`e^y-1\le y(1+e^y)/2`$이므로 $`E<.078\theta^2`$다. 따라서
```math
 \tfrac12+(\pi/\theta-1)E<\tfrac12+.078c^2<.695,\qquad
 M<\min(.0605\theta^2,.096\theta,.15). \tag{3}
```
기울기 상한에는 $`V/\theta^2\le W:=.184/(3c)+\pi\cdot.406/(36\sqrt3)`$와 $`W/(1-W^2c^4/2)<.0605`$를 썼다.

**공통으로 쓰는 접합 논증.** $`J_0(u)=m-iY\tanh(u/2),\ p=e^u/(1+e^u)`$라 두고
```math
 g(u)=\log\frac{\sin(\theta p)}{\sin(\theta(1-p))},\qquad
 \Phi(u)=g(u)+i\theta,\qquad J_0(\Phi(u))=f(J_0(u))
```
로 쓴다. 실축에서 실수인 가지다. [Sector §2](Sector.md)의 사인 곱 증명은 (1)–(3)으로 그대로 성립한다. 실제로 $`t=|\Re u|\le3,\ |\Im u|\le\pi-.84\theta+Mt`$에서
```math
 |p(1-p)|^{-1}\ge\frac{.81\cdot.84^2}{1+.81\cdot.15^2}\theta^2>.56\theta^2,
 \qquad |\arg g'|\le\arcsin(.406/.56)<.82 .
```
여기서는 $`\sin(\pi/4)/(\pi/4)>.9`$, $`\sin(.82)\ge.82-.82^3/6`$이면 충분하다. $`t\ge3`$에서는 모든 높이에서
```math
 \max\left(\left|g(u)-u+\operatorname{sgn}(\Re u)\ell\right|,
 |g'(u)-1|,\ |1/g'(u)-1|\right)\le1.2A e^{-t},\quad |g(u)-u|<.52. \tag{4}
```
실제로 $`1/((1-.05)^2-.05)<1.2`$다. 두 범위에서 $`\Re g'>0`$이고, $`0\le s<\pi`$인 해당 부분에서는
```math
 0\le\Im g(t+is)\le s,\qquad \Re g(t+is)\le t,\qquad
 \Im g(t+i\theta)\ge\theta e^{-1/\pi}>.727\theta . \tag{5}
```
따라서 $`|\Im u|<\theta`$에서 단사인 $`g`$의 상은 $`|\Im u|\le.727\theta`$를 포함한다.

[Sector §3](Sector.md)의 고정점 구성과 그 절의 식 (5)에 대한 부호 논증, 허수축의 단조성을 적용한다. 가정은 (2)와
```math
 1.4/(4\pi)+\pi/(36\sqrt3)<.17,\qquad 1.4/(4\pi)+1.4\cdot.242/\pi<.22
```
로 충족된다. 그 결과 $`\chi(i\pi)=i\pi`$인 좌표가 $`\theta\le\Im u\le2\pi`$를
$`\tau(x)\le\eta\le\tau(x)+2\pi`$, $`v=x+i\eta`$로 보낸다. $`\Sigma=\chi^{-1}`$라 쓰자. $`h=\tau(0)`$이고 $`\tau`$는 짝함수다. $`x,t\ge0`$에서
```math
 b\le\Re\chi'\le|\chi'|\le B,\quad 0\le\tau'(x)\le M,\quad
 0\le\tan\arg\chi'(t+is)\le M,\qquad
 x/B\le\Re\Sigma(v)\le x/b .
```
$`d(s)=\chi'(is)>0`$는 감소하며 $`\int_\theta^{2\pi}d=2\pi`$다. $`2T=\int_\pi^{\pi+2\theta}d`$로 두면 $`0<h=\pi-\int_\theta^\pi d,\ \theta<T\le\theta B<\pi`$다. 또 $`2(T-h)=\int_\theta^\pi d-\int_{\pi+2\theta}^{2\pi}d`$이므로 첫 적분은 $`(\pi-\theta)2\pi/D`$ 이상이고 끝 적분은 $`(\pi-2\theta)2\pi/D`$ 이하다. 이는 $`d`$가 감소하기 때문이며 $`\theta=c`$이면 끝 적분은 0이다. 상한에는 $`b\le d\le B`$와 (3)을 쓴다. 따라서
```math
 \pi\theta/D\le T-h\le b\theta\bigl(\tfrac12+(\pi/\theta-1)E\bigr)<.695 b\theta . \tag{6}
```

## 3. 세 띠로 연장하기

$`\Sigma(v)=t+is`$로 쓴다. 대칭으로 $`x\ge0`$만 보면 된다. 높이 $`\eta=T+j\pi`$ $`(j=-1,0,1,2)`$의 상을 $`s_j(t)`$라 쓰고 우선 기본 영역에 놓인 부분을 본다. $`s'_j=-\tan\arg\chi'`$다. $`s_1(0)`$은 $`[\pi,\pi+2\theta]`$에서 밀도 $`d`$의 중앙값이므로
```math
 \pi+.84\theta<\pi+(1-E_1)\theta\le s_1(0)\le\pi+\theta .
```
실제로 양쪽 적분이 같으므로 중앙값 왼쪽의 길이는 $`2\theta b/(B+b)`$ 이상이고 $`d`$는 감소한다.

```math
 r_c=6/\theta,\qquad X_c=B(r_c+.52)
```
로 택한다. $`MX_c<.0605(6+.52c)B\theta<.428B\theta<T-h`$다. [Sector §4 식 (7)](Sector.md)과 같이 $`T-\pi\le\eta\le T+2\pi`$에
```math
 \Sigma(v)=
 \begin{cases}
 2\pi i+g^{-1}(\Sigma(v-2\pi i)-i\theta)&(\eta>\tau(x)+2\pi),\\
 \Phi(\Sigma(v+2\pi i)-2\pi i)&(\eta<\tau(x))
 \end{cases}                                                     \tag{7}
```
를 쓴다. 실제로 $`\chi(t+2\pi i)=\chi(g(t)+i\theta)+2\pi i`$로 경계식이 일치하므로 첫 이음선에서는 모레라 정리로, 이후에는 합성으로 연장한다. 다음 확인은 바깥 변의 각 유한점 근방까지 유효하다.

* 위쪽에서는 한 번 내리면 기본 영역이다. $`\Re\Sigma'\le1/b`$를 수직 적분하면 역함수 입력의 허수부는 $`0`$과 $`(T-h)/b<.695\theta`$ 사이이므로 (5)를 쓴다.
* $`x\le X_c`$이면 $`\tau(x)<T`$이므로 아래쪽도 한 번이면 된다. $`g`$에 넣는 $`t'+is'`$는 $`s_1(t')-2\pi\le s'\le0`$을 만족한다. 실제로 옮긴 높이는 $`T+\pi`$ 이상이고 $`\Im\chi(t'+is)`$는 $`s`$에 따라 증가한다. 이때 $`t'\le X_c/b`$이므로 (6)에 의해 $`\Im\chi(t'+i\theta)\le h+MBX_c/b<h+.695B\theta<T+\pi`$다. 위 변은 $`T+\pi`$보다 높아 $`s_1`$을 $`[0,t']`$에서 쓸 수 있다. 따라서 $`|s'|\le\pi-.84\theta+Mt'`$다. 두 방향 모두 $`|\arg g'|<.82,\ |\arg\chi'|\le.17`$에서 $`\Re\Sigma'>0`$이다.
* $`x\ge X_c`$에서 아래로 $`n`$번 연장하면 $`\tau(x)-(T-\pi)<\pi+Mx`$이므로 $`n\le N=1.5+Mx/(2\pi)`$다. $`n=1`$이면 (4)로 $`t>x/B-.52\ge r_c`$다. $`n\ge2`$이면 $`Mx>\pi`$여서 $`x>20.9,\ \theta x>\pi/.096`$이다. 모든 중간 실수부는 (4)를 차례로 써서
  ```math
   r_0=x/B-.52N>.628x-.78>\max(12,6/\theta)
  ```
  보다 크다. $`Ne^{-r_0}\le(1.5+.15x/(2\pi))e^{-.628x+.78}`$의 우변은 감소하며 $`x=20.9`$에서 $`2e^{-12}`$보다 작다. $`e^{-12}<.05^4`$와 (1)에서 도함수에 곱해지는 $`g'`$들의 곱과 그 역수는 모두 1에서 $`e^{1.2ANe^{-r_0}}-1<.001\theta^2`$ 이내다. 따라서 여기서도 $`\Re\Sigma'>0`$이다.

양 끝에서는 $`\tau(x)`$가 $`|x|`$와 함께 무한대로 간다. 실제로 기본 띠의 오른쪽 끝에서 $`\chi'\to1/\bar\beta`$이므로 $`\tau'\to\ell/D>0`$이다. 따라서 $`|x|`$가 충분히 크면 세 띠 전체에서 여러 번 아래로 연장하며 도함수 곱의 오차는 균일하게 0으로 간다. 특히 $`x\to-\infty`$일 때 세 띠에 균일하게 $`\Sigma'\to\beta`$다. 반대쪽 극한은 $`\bar\beta`$다. [Sector §4](Sector.md)처럼 수평선 위에서 $`t`$는 실수 전체를 엄격히 증가하며 덮고, $`t`$를 고정하면 $`\partial s/\partial\eta=1/\Re(1/\Sigma')>0`$이다. 이로써 네 그래프가 전역에서 정의되고 $`\Sigma`$는 단사다.

## 4. 대응점에서 얻는 네 그래프의 순서

보일 것은
```math
                 s_1-2\pi<s_{-1}<s_2-2\pi<s_0<s_1 .                \tag{8}
```
$`s_+=s_2(t)-2\pi`$라 쓰자. (7)은 모든 $`t\ge0`$에서
```math
 \Phi(t+i s_+)=t_0+i s_0(t_0),\qquad
 \Phi(t_1+i(s_1(t_1)-2\pi))=t+i s_{-1}(t)                          \tag{9}
```
를 준다. 각 식에서 두 점의 $`v`$ 좌표는 같은 $`x`$를 갖고 높이가 $`2\pi`$ 차이 난다. 따라서 $`t_0,t_1\ge0`$이다.

**양 끝 $`t\ge r_c`$.** $`1.2Ae^{-r_c}<.011\theta^2`$다. 아래로 한 번 연장할 때 입력 실수부가 3 이하면 (5)에 모순이고, 3 이상이면 $`\ell>1.2Ae^{-3}`$에서 입력 실수부가 $`t`$ 이상이다. 위로 연장할 때는 역함수의 출력 실수부가 $`t`$다. 따라서 기본 영역의 해당 점에서의 $`\chi'`$를 써서
```math
 Z_*:=1/\Sigma'=\chi'(1+\epsilon),\qquad
 |\epsilon|\le.011\theta^2,\qquad
 \Re Z_*\ge b-.011B\theta^2>1+.04\theta .
```
이에 따라 연속한 두 그래프의 간격은 $`\pi/(1+.04\theta)`$ 이하이므로 (8)의 첫째와 셋째 부등식이 나온다.

$`j=0,1`$에는 **모든** $`t\ge0`$에서 $`s'_j(t)\le.018\theta^2`$가 성립한다. 기본 영역에서는 기울기가 0 이하다. 이 두 선이 기본 영역 밖으로 나가는 경우는 $`x>X_c`$에서 아래로 연장할 때뿐이므로 $`t>r_c`$다. $`\Im\chi'\ge0`$이므로 $`s'_j=-\Im Z_*/\Re Z_*\le.011B\theta^2`$다.

(9)의 $`t_1`$도 위와 같이 $`t_1\ge t`$다. 따라서 (4)에서 $`0\le t-t_0,t_1-t\le.195\theta^2`$이고, 두 식 모두 높이의 증가량과 $`\theta`$의 차이는 절댓값이 $`.011\theta^2`$ 이하다. 앞의 한쪽 기울기 상한으로
```math
\begin{aligned}
 s_+-s_{-1}(t)
 &\ge 2\pi-2\theta-s_1(t_1)+s_0(t_0)-.022\theta^2\\
 &\ge 2\pi-2\theta-\frac{\pi}{1+.04\theta}
      -.022\theta^2-2\cdot.018\cdot.195\theta^4>.05\theta .
\end{aligned}
```
마지막에는 $`2\theta\le\pi`$와 $`.04\pi/(1+.04c)-.022c-2\cdot.018\cdot.195c^3>.05`$를 썼다.

**중앙 $`0\le t\le r_c`$.** 이때는 $`x<X_c`$다. 기본 영역에서는 $`t\ge x/B`$이고 위로 연장할 때도 (5)로 같은 부등식이 성립한다. 아래로 연장하는 경우는 §3에서 확인했다. 따라서 $`s_0,s_1`$은 기본 영역에 있고 $`s_2,s_{-1}`$은 각각 한 번 연장한다. (5)–(7)로
```math
 0<s_+<\theta<s_0(t)\le\theta+(T-h)/b<1.695\theta .
```
또 $`t_0\le t`$이고 $`\Im\chi(t_0+i\theta)\le h+MBt_0`$이므로 수직 적분으로
```math
 s_+\ge s_0(t_0)-\theta\ge (T-h-MBt_0)/B>.428\theta-Mt . \tag{10}
```

$`a_1=2\pi-s_1`$이라 하자. $`t_1>3`$이면 (4), $`t_1\le3`$이면 (5)에서 $`t\le t_1\le r_c+.52`$다. §3에서 확인한 기본 영역의 기울기로
```math
 \pi-\theta\le a_1(t_1)\le\pi-.84\theta+M(r_c+.52)<\pi-.42\theta .
```
따라서 (5)와 켤레대칭으로 $`s_{-1}(t)\ge\theta-a_1(t_1)>-\pi+1.42\theta>s_1(t)-2\pi`$다.

반대 방향에는 $`a_1(t_1)\ge\pi-\theta\ge\theta`$와 $`\Re g'>0`$을 쓴다. $`t\le1.5`$이면
```math
 s_{-1}(t)\le\theta-\Im g(t_1+i\theta)<.273\theta<.428\theta-Mt .
```
$`u=y+i\theta,\ y\ge1.5`$이면 $`\cos\theta\ge0`$이므로 $`|p(1-p)|\le e^{-y}`$다. [Sector §2 식 (2)](Sector.md)의 곱으로 $`|g'(u)-1|\le Ae^{-y}/(1-e^{-1.5})`$이다. 수평 적분으로 $`t\ge1.5`$에서
```math
 s_{-1}(t)/\theta\le1-\Im g(t_1+i\theta)/\theta
 \le \frac{.406c}{1-e^{-1.5}}e^{-t}<.83e^{-t}<.428-Mt/\theta .
```
실제로 $`1.5\le t\le3`$에서는 볼록함수 $`.83e^{-t}`$와 직선 $`.428-.096t`$를 양 끝에서 비교한다. 이후에는 $`.83e^{-3}<.428-6\cdot.0605`$면 충분하다. (10)과 합하면 (8)이 증명된다.

## 5. 두 원판과 수직 절단선

$`\omega=e^{iT},\ w(\zeta)=(\omega-e^\zeta)/(1-\omega e^\zeta)`$라 두자. $`0<\Im\zeta<\pi`$에서
```math
\begin{gathered}
 U_X(\zeta)=\Sigma(\zeta+i(T+\pi))-2\pi i,\qquad
 U_{Y_1}(\zeta)=\Sigma(\zeta+i(T-\pi)),\\
 V(w(\zeta))=J_0(U_V(\zeta))\quad(V=X,Y_1).
\end{gathered}
```
[Sector §4의 세 사상](Sector.md)과 같이 외부 사상 $`Z`$에는 $`-\pi<\Im\zeta<0`$에서 $`U_X`$와 같은 식을 쓴다. (8)과 $`-\pi<s_1(0)-2\pi<s_0(0)<\pi`$로 두 내부 사상은 극이 없고, 세 사상은 각자 단사다. $`\Sigma(i(\pi+2T))=i(\pi+2\theta)`$에서 $`X(0)=0`$이다. $`\theta=\pi/2`$이면 이 점은 위쪽 이음선에 놓이며 (7)이 그 근방까지 성립한다. (7)에서 $`Y_1=f\circ X`$이고, $`Z`$는 $`-1`$을 지나는 호에서 $`X`$, $`1`$을 지나는 호에서 $`Y_1`$과 일치한다. 각 사상은 실축 대칭이며 두 끝을 제외한 호를 넘어 정칙으로 연장되고 거기서 도함수가 0이 아니다. 무한대에서 $`Z(w)=\kappa w+O(1)`$, $`\kappa=Yd(\pi)/\sin T>0`$이다.

네 그래프 $`p_0,p_1,p_2,p_3`$를 (8)의 처음 네 항으로 잡으면 $`U=X(\mathbb D)\cup Y_1(\mathbb D)`$는 $`p_0<s<p_3`$의 $`J_0`$에 의한 상이다. $`U`$는 유계이고 실축 단면이 0과 1을 포함하는 열린 구간이다. $`Z`$의 상은 $`\overline U`$의 바깥이다. 반대쪽 호의 값인 왼쪽의 $`Y_1`$과 오른쪽의 $`X`$는 각각 $`p_1,p_2`$에 있으므로 양 끝을 제외하면 $`U`$ 내부에 있다.

**끝 전개와 이동.** $`d_*=\Re\beta\in[3/4,1)`$이다. [기하 부록 §6](../WeldingGeometry.md)의 국소 선형화 $`\xi(P)=0,\ \xi'(P)=1,\ \xi\circ f=e^\Lambda\xi`$를 쓰면 $`u=e^\zeta\to0`$에서
```math
 \xi(X(w(\zeta)))=C_0e^{\beta\zeta}B_0(u),\qquad
 C_0\ne0,\quad B_0(0)=1 .                                         \tag{11}
```
실제로 외부의 $`Z`$와 내부의 $`X`$에 대해 $`\xi(V)/e^{\beta\zeta}`$를 붙일 수 있다. 오른쪽 호에서는 $`e^{2\pi i\beta}e^\Lambda=1`$을 쓴다. $`\Sigma(v)=\beta v+o(|\Re v|)`$이므로 이 비와 역수는 모두 $`e^{o(|\Re\zeta|)}`$ 크기여서 원점이 제거 가능하다. 따라서 $`B_0`$는 정칙이고 세 도함수의 절댓값은 $`|w-\omega|^{d_*-1}`$과 비교된다. 다른 끝에서는 켤레대칭을 쓴다. $`\xi(J_0(U_X))\sim-2iYe^{U_X}`$이므로 (11)의 연속 로그를 취하면 $`U_X=\beta\zeta+O(1)`$이다. 또 $`\Sigma'\to\beta`$를 수직 적분하면 $`U_{Y_1}-U_X\to2\pi i(1-\beta)=\Lambda`$다. 이로써 [Lift §1](Lift.md)의 좌표 가정이 성립한다.

```math
 \Delta=\Lambda/\beta,\quad
 \nu=\frac{2\pi\theta}{\ell^2+\theta^2}>3,\qquad
 0<\delta=\Im\Delta=\frac{2\pi(\theta D-\ell^2)}{D^2+\ell^2}<\pi .
```
이는 (1)과 $`\delta\le2\pi\theta/D`$에서 나오며 [`nu_gt_three`](../../TetrationEnergy/Single/General/Sector.lean), [`phase_lt_pi`](../../TetrationEnergy/Single/General/UpperShift.lean)도 참조할 수 있다. $`\psi(u)=u\exp(\log B_0(u)/\beta)`$라 두면 $`\psi'(0)=1`$이다. (11)에서
```math
 \epsilon_\pm(\zeta)=\log
 \frac{\psi^{-1}(e^{\pm\Delta}\psi(e^\zeta))}{e^{\zeta\pm\Delta}}
```
로 정한다. 로그는 0으로 가는 가지다. 이는 $`u`$의 정칙함수로 원점에서 사라지므로 $`\epsilon_\pm,\epsilon_\pm'=O(e^{\Re\zeta})`$다. $`x\to-\infty`$에서 이동한 점은 $`0<\delta<\pi`$에 의해 띠 내부에 있고
```math
 Y_1(w(x))=X(w(x+\Delta+\epsilon_+(x))),\qquad
 X(w(x+i\pi))=Y_1(w(x+i\pi-\Delta+\epsilon_-(x+i\pi))).
```
실제로 $`\zeta+\log B_0(e^\zeta)/\beta`$의 변화량은 정확히 $`\pm\Delta`$다. 지수함수를 취한 뒤의 정수 차이는 끝에서 0으로 간다.

**극한.** [가중 푸리에 하한](WeightedSymbol.md)에서 $`r=0`$을 택한다. 그 글의 $`A=1`$은 $`d_*<1,\ 0<1/(\nu-1)<1`$로 비공명 조건을 만족한다. [Lift의 분류식 (6)](Lift.md)에는 상수항만 남는다. 실제로 [VerticalCut §2](VerticalCut.md)에서 $`\lambda=0`$이면 $`\mathcal N(H)<\infty`$는 리프트의 하디 조건이고 $`F_H=G_H`$는 $`X(\mathbb D)`$에서 $`H(f)=f'H`$와 동치다. 따라서 $`H`$는 원점 값으로 정해지며 $`H(0)=1`$이면 실축에서 크네저 속도다. 이 유일성과 위의 이동식이 [VerticalCut §2 식 (6)](VerticalCut.md)의 충분조건이다. 따라서 그 글 §5에 의해 접합 다항식과 정리의 에너지 조건을 만족하는 허용 함수열 모두 각 고정 차수의 도함수까지 같은 극한으로 균등수렴한다. $`\square`$
