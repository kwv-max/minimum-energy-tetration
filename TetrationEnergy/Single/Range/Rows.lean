import TetrationEnergy.Single.Range.RowTests
import TetrationEnergy.Single.Range.Nodes

/-! Rational witnesses checked by Lean. Each proof applies to the closed
interval between its nodes, without rounding a base to its nearest node. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set
set_option maxHeartbeats 1600000

def row0 : Row :=
  ⟨1.08646, 1.096, 0.1890408, 0.1909051, 0.0402709, 0.1077685, 0.0448248,
    0.8030262, 0.8246813, 1.5622636, 1.5674329,
    0.0642203, 0.0643532, 0.1329488, 1.139836, 0.060862, 0.0609751, 0.1330647, 0.2493368,
    0.0020918, 0.0045474, 0.6056451, 0.0371823, 1.2561953, 0.057204, 0.3318937, 3.120386, 0.327292, 0.0146609, 0.0042716,
    0.1933608, 0.017152, 0.0103873, 0.5675519, 0.6216297, 1.2948047, 1.3314564, 1.2152332, 1.2263265, 1.1654427,
    0.9714951⟩

theorem row0_ok : row0.OK := by
  refine ⟨⟨node0,node1,node0_ok,node1_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row0, node0, node1, Fixed.ePoly]
  · constructor <;> norm_num [row0, Fixed.ePoly]
  · constructor <;> norm_num [row0, Fixed.ePoly]
  · constructor <;> norm_num [row0, max_def]
  · constructor <;> norm_num [row0]

def row1 : Row :=
  ⟨1.096, 1.11, 0.1908312, 0.1935742, 0.0414664, 0.1107611, 0.0461433,
    0.77152, 0.8030265, 1.5541024, 1.5622639,
    0.0661203, 0.0662653, 0.1331142, 1.1398831, 0.0626623, 0.0627857, 0.1332368, 0.2537721,
    0.0022137, 0.0048172, 0.6072841, 0.0384491, 1.2611493, 0.0588961, 0.3370428, 3.1062925, 0.3322226, 0.0152228, 0.0044751,
    0.1961779, 0.0176283, 0.0105706, 0.5719153, 0.6333727, 1.3078093, 1.3523532, 1.2175937, 1.2304049, 1.1655972,
    0.9762363⟩

theorem row1_ok : row1.OK := by
  refine ⟨⟨node1,node2,node1_ok,node2_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row1, node1, node2, Fixed.ePoly]
  · constructor <;> norm_num [row1, Fixed.ePoly]
  · constructor <;> norm_num [row1, Fixed.ePoly]
  · constructor <;> norm_num [row1, max_def]
  · constructor <;> norm_num [row1]

def row2 : Row :=
  ⟨1.11, 1.13, 0.1934624, 0.1973967, 0.0432139, 0.1151237, 0.0480706,
    0.7271032, 0.7715203, 1.5412774, 1.5541027,
    0.0688975, 0.0690616, 0.1333696, 1.13996, 0.0652936, 0.0654332, 0.1335025, 0.2601842,
    0.002398, 0.0052256, 0.6096411, 0.0403178, 1.2683472, 0.0613738, 0.3444474, 3.0860057, 0.3393008, 0.0160586, 0.0047819,
    0.2002245, 0.0183227, 0.0108423, 0.5783741, 0.6500222, 1.3269377, 1.3824306, 1.2210769, 1.2363145, 1.1657911,
    0.9823118⟩

theorem row2_ok : row2.OK := by
  refine ⟨⟨node2,node3,node2_ok,node3_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row2, node2, node3, Fixed.ePoly]
  · constructor <;> norm_num [row2, Fixed.ePoly]
  · constructor <;> norm_num [row2, Fixed.ePoly]
  · constructor <;> norm_num [row2, max_def]
  · constructor <;> norm_num [row2]

def row3 : Row :=
  ⟨1.13, 1.154, 0.1972429, 0.201989, 0.0453744, 0.1204972, 0.0504527,
    0.6747832, 0.7271035, 1.524123, 1.5412777,
    0.0723307, 0.0725206, 0.1342125, 1.1406441, 0.0685343, 0.0686958, 0.1343592, 0.2679897,
    0.002635, 0.005752, 0.6124936, 0.042654, 1.2771654, 0.0644422, 0.353409, 3.061423, 0.3478479, 0.0171151, 0.0051765,
    0.2051062, 0.0191779, 0.0112366, 0.5884235, 0.6683263, 1.3545284, 1.418856, 1.2261199, 1.2434918, 1.1666147,
    0.9884794⟩

theorem row3_ok : row3.OK := by
  refine ⟨⟨node3,node4,node3_ok,node4_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row3, node3, node4, Fixed.ePoly]
  · constructor <;> norm_num [row3, Fixed.ePoly]
  · constructor <;> norm_num [row3, Fixed.ePoly]
  · constructor <;> norm_num [row3, max_def]
  · constructor <;> norm_num [row3]

def row4 : Row :=
  ⟨1.154, 1.18, 0.2018006, 0.2069737, 0.0477945, 0.1264919, 0.0531203,
    0.6193964, 0.6747835, 1.5034402, 1.5241233,
    0.0761761, 0.0763979, 0.1354784, 1.141762, 0.0721551, 0.0723436, 0.1356416, 0.2765903,
    0.002913, 0.0063706, 0.6156142, 0.0453059, 1.286956, 0.0678879, 0.3632125, 3.0344924, 0.3571729, 0.0183296, 0.0056394,
    0.2104315, 0.020132, 0.011719, 0.6009971, 0.6870116, 1.3878834, 1.458744, 1.2322522, 1.2513995, 1.1678505,
    0.9937289⟩

theorem row4_ok : row4.OK := by
  refine ⟨⟨node4,node5,node4_ok,node5_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row4, node4, node5, Fixed.ePoly]
  · constructor <;> norm_num [row4, Fixed.ePoly]
  · constructor <;> norm_num [row4, Fixed.ePoly]
  · constructor <;> norm_num [row4, max_def]
  · constructor <;> norm_num [row4]

def row5 : Row :=
  ⟨1.18, 1.207, 0.2067569, 0.2121644, 0.0503975, 0.1329123, 0.0559886,
    0.5634029, 0.6193967, 1.479745, 1.5034405,
    0.0803116, 0.0805716, 0.1368917, 1.1430057, 0.0760455, 0.0762662, 0.1370739, 0.285691,
    0.0032268, 0.0070704, 0.6188886, 0.0481995, 1.2974023, 0.0716049, 0.3734994, 3.0061922, 0.3669288, 0.0196736, 0.0061628,
    0.2160082, 0.0211538, 0.012253, 0.6148309, 0.7060042, 1.4242218, 1.500659, 1.2389823, 1.2597874, 1.1691459,
    0.9975415⟩

theorem row5_ok : row5.OK := by
  refine ⟨⟨node5,node6,node5_ok,node6_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row5, node5, node6, Fixed.ePoly]
  · constructor <;> norm_num [row5, Fixed.ePoly]
  · constructor <;> norm_num [row5, Fixed.ePoly]
  · constructor <;> norm_num [row5, max_def]
  · constructor <;> norm_num [row5]

def row6 : Row :=
  ⟨1.207, 1.234, 0.2119241, 0.2173685, 0.0530947, 0.1395361, 0.0589593,
    0.5090616, 0.5634032, 1.4538955, 1.4797453,
    0.084596, 0.0848999, 0.1383849, 1.144308, 0.0800728, 0.0803305, 0.1385879, 0.2949699,
    0.0035681, 0.0078332, 0.6221981, 0.0512429, 1.3081468, 0.0754688, 0.3838964, 2.977546, 0.376758, 0.0211081, 0.0067338,
    0.2216338, 0.022208, 0.0128201, 0.6293997, 0.7246379, 1.4621728, 1.5430885, 1.2460679, 1.2683625, 1.1704214,
    0.9996163⟩

theorem row6_ok : row6.OK := by
  refine ⟨⟨node6,node7,node6_ok,node7_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row6, node6, node7, Fixed.ePoly]
  · constructor <;> norm_num [row6, Fixed.ePoly]
  · constructor <;> norm_num [row6, Fixed.ePoly]
  · constructor <;> norm_num [row6, max_def]
  · constructor <;> norm_num [row6]

def row7 : Row :=
  ⟨1.234, 1.26, 0.2171122, 0.2223911, 0.0557831, 0.1461114, 0.0619191,
    0.4583832, 0.5090619, 1.4270706, 1.4538958,
    0.0888657, 0.0892181, 0.1399068, 1.145625, 0.0840829, 0.0843813, 0.1401318, 0.3040786,
    0.0039246, 0.0086317, 0.6254186, 0.0543222, 1.3187884, 0.079334, 0.3940139, 2.9496292, 0.3862922, 0.0225814, 0.0073332,
    0.2270983, 0.0232545, 0.0134001, 0.6441815, 0.7422161, 1.5003429, 1.5844438, 1.253255, 1.2768017, 1.1716363,
    1⟩

theorem row7_ok : row7.OK := by
  refine ⟨⟨node7,node8,node7_ok,node8_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row7, node7, node8, Fixed.ePoly]
  · constructor <;> norm_num [row7, Fixed.ePoly]
  · constructor <;> norm_num [row7, Fixed.ePoly]
  · constructor <;> norm_num [row7, max_def]
  · constructor <;> norm_num [row7]

def row8 : Row :=
  ⟨1.26, 1.285, 0.2221238, 0.2272336, 0.058455, 0.1526203, 0.0648589,
    0.411255, 0.4583835, 1.3995864, 1.4270709,
    0.0931083, 0.0935138, 0.1412704, 1.1467436, 0.0880695, 0.0884125, 0.1415182, 0.3130073,
    0.0042953, 0.0094634, 0.6285468, 0.0574281, 1.3293124, 0.0831896, 0.4038415, 2.9224744, 0.3955233, 0.0240895, 0.0079599,
    0.2324019, 0.0242904, 0.0139707, 0.658419, 0.7592863, 1.5372427, 1.6246914, 1.2602653, 1.2851114, 1.1725585,
    1⟩

theorem row8_ok : row8.OK := by
  refine ⟨⟨node8,node9,node8_ok,node9_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row8, node8, node9, Fixed.ePoly]
  · constructor <;> norm_num [row8, Fixed.ePoly]
  · constructor <;> norm_num [row8, Fixed.ePoly]
  · constructor <;> norm_num [row8, max_def]
  · constructor <;> norm_num [row8]

def row9 : Row :=
  ⟨1.285, 1.307, 0.2269685, 0.2314932, 0.0608783, 0.1585027, 0.0675237,
    0.3711329, 0.4112553, 1.3741054, 1.3995867,
    0.0969554, 0.0974134, 0.1428021, 1.1480797, 0.0916737, 0.0920607, 0.1430721, 0.3209941,
    0.0046449, 0.0102494, 0.6313256, 0.060283, 1.3388035, 0.0866986, 0.4125714, 2.8983218, 0.4036979, 0.0254956, 0.0085557,
    0.2370979, 0.0252266, 0.0145306, 0.6726042, 0.7732658, 1.5730077, 1.6604789, 1.2671138, 1.2925343, 1.173698,
    0.9999977⟩

theorem row9_ok : row9.OK := by
  refine ⟨⟨node9,node10,node9_ok,node10_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row9, node9, node10, Fixed.ePoly]
  · constructor <;> norm_num [row9, Fixed.ePoly]
  · constructor <;> norm_num [row9, Fixed.ePoly]
  · constructor <;> norm_num [row9, max_def]
  · constructor <;> norm_num [row9]

def row10 : Row :=
  ⟨1.307, 1.324, 0.2312587, 0.2347736, 0.0627982, 0.1631494, 0.0696336,
    0.3410227, 0.3711332, 1.3536296, 1.3741057,
    0.1000026, 0.1005053, 0.1444642, 1.1496428, 0.0945127, 0.0949369, 0.1447534, 0.3272407,
    0.0049304, 0.0108923, 0.6334898, 0.0625692, 1.3462769, 0.0894862, 0.4193704, 2.8794913, 0.4100475, 0.0266353, 0.0090467,
    0.2407356, 0.0259662, 0.0150324, 0.6857012, 0.7826486, 1.6047925, 1.6883489, 1.2732419, 1.2983031, 1.1751357,
    0.9994223⟩

theorem row10_ok : row10.OK := by
  refine ⟨⟨node10,node11,node10_ok,node11_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row10, node10, node11, Fixed.ePoly]
  · constructor <;> norm_num [row10, Fixed.ePoly]
  · constructor <;> norm_num [row10, Fixed.ePoly]
  · constructor <;> norm_num [row10, max_def]
  · constructor <;> norm_num [row10]

def row11 : Row :=
  ⟨1.324, 1.33724, 0.2345818, 0.2373309, 0.0643225, 0.1668304, 0.0713081,
    0.318124, 0.341023, 1.3372302, 1.3536299,
    0.1024215, 0.1029617, 0.1456986, 1.1507796, 0.0967675, 0.0972228, 0.1460034, 0.3321629,
    0.0051631, 0.0114167, 0.6351856, 0.064401, 1.3521988, 0.0917052, 0.4246979, 2.8647243, 0.4150123, 0.0275572, 0.009449,
    0.2435847, 0.026552, 0.015426, 0.6958244, 0.7900926, 1.6294268, 1.7102139, 1.2780244, 1.302862, 1.1761401,
    0.9982819⟩

theorem row11_ok : row11.OK := by
  refine ⟨⟨node11,node12,node11_ok,node12_ok,?_⟩,?_,?_,?_,?_⟩
  · constructor <;> norm_num [row11, node11, node12, Fixed.ePoly]
  · constructor <;> norm_num [row11, Fixed.ePoly]
  · constructor <;> norm_num [row11, Fixed.ePoly]
  · constructor <;> norm_num [row11, max_def]
  · constructor <;> norm_num [row11]

end TetrationEnergy.Single.RangeProof
