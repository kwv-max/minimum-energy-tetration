import TetrationEnergy.Single.Range.Node

/-! The real endpoints of the common subdivision, verified in the kernel. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open private TetrationEnergy.Single.Fixed.sPoly TetrationEnergy.Single.Fixed.cPoly
  from TetrationEnergy.Single.Fixed.FixedBounds

set_option maxHeartbeats 1800000

def node0 : Node :=
  ⟨1.08646, 0.8849841641, 0.8849841644, 0.4656211216, 0.4656211219,
    0.57162459, 0.57162462, 1.77114208, 1.77114217, 0.20511022, 0.20511025⟩

theorem node0_ok : node0.OK := by
  constructor <;> norm_num [node0, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node1 : Node :=
  ⟨1.096, 0.8893858506, 0.8893858509, 0.4571573124, 0.4571573127,
    0.56335999, 0.56336002, 1.75656461, 1.7565647, 0.20889128, 0.20889131⟩

theorem node1_ok : node1.OK := by
  constructor <;> norm_num [node1, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node2 : Node :=
  ⟨1.11, 0.8956986855, 0.8956986858, 0.4446615166, 0.4446615169,
    0.55104945, 0.55104948, 1.73507292, 1.73507301, 0.21451121, 0.21451124⟩

theorem node2_ok : node2.OK := by
  constructor <;> norm_num [node2, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node3 : Node :=
  ⟨1.13, 0.9044121892, 0.9044121895, 0.4266598078, 0.4266598081,
    0.53308168, 0.53308171, 1.70417593, 1.70417602, 0.22268768, 0.22268771⟩

theorem node3_ok : node3.OK := by
  constructor <;> norm_num [node3, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node4 : Node :=
  ⟨1.154, 0.9143905834, 0.9143905837, 0.4048331268, 0.4048331271,
    0.51091669, 0.51091672, 1.66681844, 1.66681853, 0.23273162, 0.23273165⟩

theorem node4_ok : node4.OK := by
  constructor <;> norm_num [node4, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node5 : Node :=
  ⟨1.18, 0.9246060123, 0.9246060126, 0.3809248242, 0.3809248245,
    0.48614358, 0.48614361, 1.62603343, 1.62603352, 0.24390199, 0.24390202⟩

theorem node5_ok : node5.OK := by
  constructor <;> norm_num [node5, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node6 : Node :=
  ⟨1.207, 0.9345527345, 0.9345527348, 0.3558246563, 0.3558246566,
    0.4595571, 0.45955713, 1.58337254, 1.58337263, 0.25582515, 0.25582518⟩

theorem node6_ok : node6.OK := by
  constructor <;> norm_num [node6, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node7 : Node :=
  ⟨1.234, 0.9438182092, 0.9438182095, 0.3304651079, 0.3304651082,
    0.4320683, 0.43206833, 1.5404403, 1.54044039, 0.26808262, 0.26808265⟩

theorem node7_ok : node7.OK := by
  constructor <;> norm_num [node7, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node8 : Node :=
  ⟨1.26, 0.9520903414, 0.9520903417, 0.3058169082, 0.3058169085,
    0.40471925, 0.40471928, 1.49888161, 1.4988817, 0.28020706, 0.28020709⟩

theorem node8_ok : node8.OK := by
  constructor <;> norm_num [node8, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node9 : Node :=
  ⟨1.285, 0.959437455, 0.9594374553, 0.2819215662, 0.2819215665,
    0.37758501, 0.37758504, 1.45875742, 1.45875751, 0.29216685, 0.29216688⟩

theorem node9_ok : node9.OK := by
  constructor <;> norm_num [node9, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node10 : Node :=
  ⟨1.307, 0.9654070547, 0.965407055, 0.2607474226, 0.2607474229,
    0.35300847, 0.3530085, 1.42334317, 1.42334326, 0.30293987, 0.3029399⟩

theorem node10_ok : node10.OK := by
  constructor <;> norm_num [node10, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node11 : Node :=
  ⟨1.324, 0.9697000494, 0.9697000497, 0.244298616, 0.2442986163,
    0.33355815, 0.33355818, 1.39592619, 1.39592628, 0.31142593, 0.31142596⟩

theorem node11_ok : node11.OK := by
  constructor <;> norm_num [node11, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

def node12 : Node :=
  ⟨1.33724, 0.9728494768, 0.9728494771, 0.2314387503, 0.2314387506,
    0.31812644, 0.31812647, 1.37455002, 1.37455011, 0.31813368, 0.31813371⟩

theorem node12_ok : node12.OK := by
  constructor <;> norm_num [node12, Fixed.ePoly, TetrationEnergy.Single.Fixed.sPoly,
    TetrationEnergy.Single.Fixed.cPoly]

end TetrationEnergy.Single.RangeProof
