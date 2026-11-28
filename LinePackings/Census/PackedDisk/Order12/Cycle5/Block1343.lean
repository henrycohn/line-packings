module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1343

private def images : List Nat := [
  0xbaeae940c96100285a462018f40954a28808b2c8119d38bef42280d92046b28808b268119d51008a921ecb5227028808b288119d303eb22280d82046028808b268119d5051428a1e401a4d4484aa59e023227342540088fb214c122f20188bac1cc0128a30a517a1b7012ce119155c1b2b4c04a3222429e7342f20088fa214c012f230a0f6a175012d0309d56a173bc404ac9e2429a700af3231d13a575adc044ba6253227202d164d3479c6badc049b922532276d448bc9e022a278cd42b21e401a8d4dc04aba625322700af12298f3cd359d404b3222429e7b4d42201cd41a1585c044baa25326785eae010479b1480104a9da286d1e7bc5332300bab8c28cd352300bbb8c21008abd22c4ccef1228a30213611d664d352380bbc0c2100d2a21b0bacaf9c5352300bbb8c2b45332300bab8c29d942201cd41a15a3d42922e401a0d7267623011a2846bc0044baa25326720217755326ac677a04abd220232679d6062018f40956bc9026c2a4019cb95e066a2840094f122ca30213611d5b50808b268119cb2025063934bac672020e65532bac67451427cae401a0d951427a2e401a0d9a6362300fa2846848044bae2532a7a59428a1e401a4d2020eab132bac670120650a97921af342ce101136115465080b3a6811a0ba4880b3228119cb95e06a21a40094f0128e11913b416d75606201924095684804bb922532a7a5942921e401a0d201c964ecb19e348cdf62280da204620189b4e8b19e2f655422020f41a57bc004ab92253267ab804b326242a27b4542a21e401a4d64e362280fa204650acc010d54ba120188c1290e9da9134a0e1011561156129140188dbca0e64d42201d441a17add6e940c9610021014f322512b6f543c4abd2202326733a1200897a214cb32342280f920460088e3424c4d6eb0104a65a687d2279a480abaea11a0d9daae530498100685c04ab92253267b3142201d241a1564c04bd222429e775404b326242a2763a7622811a2046b522c4285371006602a923a071aef2bd16e940c9610020408a30a4cb228f502cf120d12b69283a4620194409561490a30216611d543c4aa5a202326772480ac2ea11a4d0544a71268b322750ad5010d34b1d0a02ed120cf2ae5093502bc2a4019cb80ab6018899b98a90af001889ab98a95d026c2a4019cb9b2362280fa204640aca30213611d5b51428a1e401a4d0104a73268a5a270104a65a28951e7bc5f42280d92046b45f42280d92046951026c2e4019cb049026c2a4019cb045f42280d92046010469b2a883aeb459428d1e401a4d0094481ab663a69658809baa811a0b030809baa811a0b0004a71268a3227,
  0x4c6762300bab8c25daae940c9610027a142a4ae401a0d9b1d622811a20467d2f22280d820467deb22280d820467008281aac52257118127a1a4852eb30044aba68532d18cd362300bab8c2891409b2c8119d54da342300f92846611409bac811a154ce362300fa28460120eab132bac6791a0e1011561156bca06a21a40094f8393623013a2846639362400bac8c28a84ca5a60239276c8d0ad960239238a84cbd2602392774d3623011a284605a6f550512b5060313523a035de46891409b2a8119d76008650ad09228f9914063aa811a17b09480188da4a0e45a6e53055810067327622811a2046a5a2c4285371006032a923a071aef29090a30216611d5a5d6e940c96100202acf120d12b6927a04aa5a20232679900a65a22451e7900c440a8e62ad165a342280f92046052cd120cf2ae50a11408b2c8119d38d9f42280d92046b11408b268119d5611409baa811a170284c812a8b3a6700948919ecb5225100c4b2a70732a985aae010479b14810086922ec742ab9090a010d4b31d07d1b7448455c0c07d236228099b0c2551f7448456c0c07a052b51a0341659090a30214611d69808281aec521f591a0e10116611540566d85ccb2bd028aa8220192419d689140a32c8119d39914063ac811a15bc1c6922840094d12a8c010d3b3a080120e53053b5106a2a4220190419d633ab0008979214c1225001895b398a92142b42a4019cda2142942e4019cd5327623809ac0c262a82201d241a16800c440a4e62a9789180b2a8e30912a008650a4c72217991c062ad0309148080a32244652ef95a8c42851710067080834a04552ed60086742ca122558d9942280f920467dab22280d82046600869baaa122178ddf42280d9204670086ac2ea1224d8d156230099b8c2742a6201924095654ae220190419d455236230099b8c28808262a8e3225775994228119204675d74848c56a04055080b3228119d3a3ef22280d82046348026d1e4522d1558808b268119d50088c81aaab3a6964d42201d441a163480483ae2532a964542a22e401a4f646d42280f9204674d9622811a2046550808b2c8119d3bbeb22280d82046a9804b3a62532299d142201cd41a164b0809baca11a15bc2ae010479b1489da062018f409548d14220192419d6626762380bac0c28a6762300bab8c201189b4e8b19e2f9c5962280fa2046651422020f41a5665142201d241a16a46cc4285371006342ce010559b14805a69231c71aeb0a2eee940c9610024b0809baaa11a17132ce010d55c24812ad5010d34b1d0052ed120cf2ae508a880a32c8119d38a880b3268119d514af001889ab98a646f42280f92046,
  0x22a8063ac811a13610148dd2674d6322a808b2c8119d3610168d12674d634d2362300b9b8c26008650a8e822578a982a22e401a4f900c412910732d4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x14991608111ac3f897e28c26007a09e03d04e81e82fc0f417b07a0ae85d5b804c9b3c25f4fa12fa7c89fb8502eaeb2264e2812fa778937db046ce1a0f3a7111461703ceaac4322580f3a800ceee9067123038bc0e1d74430d791508112304088c81fc4c00fe26b07f120833bb9c19c4880e2f0107bca1435e44e19ddd00ce245071780c3ae9881af2290ceee7867122438bc2e1b725f0d79140617744338916185d710c2f2a86173842ebbbc16dfe7079d3a83ceab82eb9d816df950baf2f85b7e582b6cdc143ec50ad80f851086c271e1e113ab309085a84446301e82ae108eff07a0ca83d06881e82d80edd4801085d837840c19be0a0bcfab048f2c024798c143ac0091db8048edb8223e0c0f015e06016d0271490138a3c0a980c04e24001df54008431002017600846a),
      (36, 0x1d37230ccd058723cb8386dd219a0478ddd1b86dbeb43591011a6fde0cce300527c0a293dc90bab6a8b5ce602ba2e032e0140babda875d1f462e6543043b717b0eb0b9a8042eae962d73040baba08b1cb685184ea15ce3b15ab4005d5da030af6c185745155e890615ef030ae9c293298)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x2d6e5f8b9a7dccbbc5a5adcde1734d6192fe08c97f0a64b54b31c83211d9920c4dbb817587913250a11d97e4c3c05817588213253a981d3e0c0e9ec5fe47a2ff1f917b2b74bba33e5adb2f28ac37170fda0b7ace64f8e7824698496b6c58b5b62458cc152be5858224198b37efa58cc132be58491d8e80acdbb053e04c1bba378db7d706b220434dfbe2ae840951c67ca7c0b0526e711b6fb59457b906b225450e79426ebcd1375c949f1e044c076124698b139c4a091a54846e29e27382f91b8a749bae504c0acf22f07c12dd29894dbf249dac324ed7e927678093b34e088f850448519234b0491a5c847646c23b1f491d8fa08dc53804e241027117808430c8bc1fc4471c621f7000c1061c847af6410f192003a00ef53d87ee38c3ea1211e71470f791b079c51a3bd437),
      (51, 0xb9bc3430aeb634dfc93aa7159633c04b19dfa175881303a819d311345ee8762e6a031558420615efc30aea665dc692be67316b7340e6adcc6ad9483935281c68bfce11ce66fb0d21324c5099262cdf7a086e214d3710a71b479ecd90e0265dd6d2d6e608b9bc00cbbca05adce017371a9ab641cd7e2b668d3c831c8509977728b5b9be2e6d77356c6f1a7952cd1a784670f1632ee8196b7300cdc52265dd46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (94, 0x1219304966dd64927e5a5521b521911c8748764a3a50a43260527cf169246b748635b2493f25219f94924fca48e9202479be118a4808c5239462915a314891248d469246a549234fa433f25248d6c91d2313e8440a47489123a47291d22b4863482431a3011203c90c6a5486351a431a7cf830548f6dd1471a11200f361007ade803d4143a3cc9fdce751ae5be8747f63fb9832319bd900614280317940187a22f12790e9ede8a74f2400eaea0076050e9e58887445401856a00c6290e99d689e57443a76fa21d3190b6ce4843ec443a7a221bce65003aac801d7542d811211086906115a8031bc4105ba20445f1007a467d08d1401ecd200f69d007aa64ddd473d85c81178404fee73e7ef0b33e84681f07648f6171c7a1d9d3c803b9e00468ee012876846f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (57, 0x34dfa32ae82e957414d218c4a99098d486318a4318c142c470a00bb522f07d911ced860830aa30a921dea6c0fdc7147bc8da3bd4111a6fd0a6ca921348796981675510b84a642715442d8a98169b510b63014a9fd42c472a00bc34fcecc01469ecfee7409e5e76462910a690f1d3bb6b89cdf9a4e6fcea6ca91534877a9a43ca4c85842605a8118a4768c522d4629132491a850e9ee2801d5f43a797200c2b90b6cd297c732400eaba16c078fa15d07c1d96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x5829ebabca9115c2d26ad45e6560eb12b07629583b0cab472a55a9e4aad40fd554316a846bd54f1f5aa7a411508d5ca7ca6e53e4f729b92ad4a7ac4a4b024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x699a1335060bda67d5cd33ea8697144897d3cda2c51ed053e967ba78b3b40fd9713cccb8aaa66e71a30c6b55554312cc3021661810330c07d9713becb8aa3646b132e76ba170a4a6ca3d12651e88b28f44191ac4ec9f7385c2931b23589573b384b8525f52671da9338f1499c7ab6c84753e55929e9c354f4e28b6c84563b3a52db21194f92aa85b039422108b18f60d8ba566c446d2618b3ba9f2aa9862ceca7a707611e752e76abd70a7febba6c16069e2aeaa85582d162a9e46e60746d2e150fd755426bf60f25f23212f666717b2e20bba6c253e508af128094f94fcbba6c053e4e92eaa85173b344a7ca6f53e4f7ae150d96e8dd8b6ce0f5ae2f02d3744966df5ab1371f529f11a94f79d4a7b80b2c3cc5961f4ac4dc7149603ca4b022525811a92c07d496040a4b021),
      (96, 0x6f6bb3bb9c6a970a4a8ded76876f99dae1492169aeceec71aa5c293237b5d99d8e350b852605a6bb43afcced70a4b8b6c84374b1f3adb2111d2d206b6c8417538c1adb2109d2c7c885b036422109318f611d0e260c446d3618b4ea05479d862d38813ab6611ec239fc4c170a800d51a7d6a8d3db987981cbe740e4418471b9db31141d5bdba0ee2f5005c292bb850555c28340e1416a6f6e84375d11170a49ee1448b70a26e383127dbdba08dff25e5c292337b7415bae98ab8524c5a6e82371c97970a4b4db41556da0d036add8db6829edb419a6d5bb136d122db689b8dab21d5b671136076d96d9c46d832be6ca70fadb3881ae7d98b6ce1e6c0ed9b5d087d583ac8ac1d66560eb1b585ad9aa3b74d51db96a8ed0b547689aa3b40ac1d8c560ec3ab076219d94f6d33436),
      (50, 0x1ea3ab103c5b366e719b0c6b5a05a6c0fdb71f80f7d6c017449e67a3effc6a47d89583ec4ab9cc3cacfe610e7220a13f982d588a0e8cdce36618d6a2bcaa01fb6e38fc43e97e21e63e859c5ac2dd6fb170b7d8b63bec5b21f42d2cf7aa2b6a0c1a34cfa7df2c954f8e1227bde0bbd475e5ed95d4f33d977b6574bd475e9e8c6e6f33da3799ea7bc98fa9e4c8dad33ea678b8e2bc10611dee76cbe4630)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x1073b168224a1c1925020a2e8d044947)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 6, 5, 2, 0, 1] 10 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 6, 5, 2, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1343
