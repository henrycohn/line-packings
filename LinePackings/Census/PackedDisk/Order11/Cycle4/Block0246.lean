module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0246

private def images : List Nat := [
  0xf9008aa446961880a38c24414d9891582880719921220a200d263ea4049861220a751e91b271a1d44009127b080819751224f5101033282449ea202066540453e48130d0aa8807c254331238a46e5ce876100f48d91ac8ea2000453902351919c69369dea49002100d37208c542a7ab5517c8a8100ef6aa359150201e6d53eb02a04091a0d5080e226a600a746110a7c40a24594921e71a8048204663a75018519518872ca030a7463910594c01468c221527c67458d2e61006300537308855222301728388caa646835020388aac00472046532938090a200ce64aac01270309487d58024dc612910ac8808d14c33923010119298672462012747194c8a415988ce5a4ad84c04ac0c2521ed000938184a43dacacc04724e35c00243080341cb9804692888742ad10095820cc74d6201ab2511cc8a6938808e49c6b6bab30120938d6d100d44288e64e22551c60124c8a40024dc61291068e697c68c598046bcea956234900b48e0daccee2000ea204684d65682926115179c6904a861220f69573012ae3094883414888ce9a565682b022a4f69c693328810093545f49c404624e35b9c025606129126a8809d18e3412371a0a20052436b40126e30948835867288014112ad4489b8c0511915090c200d07567212144019cca46291b25579d440012372e713b0809a46ca45e75100b48dd59c4ec20040356482315178806ac10462a4fac1aa3be454080f935478d0a8100f26aa2fa1502001449b994444e35008f9204c342a022a2e30a486d61591006735634bc48a3080819730090f6101032e62954c0229af4c455580ce995316008a9c0c2a21ed152460118f8a562521c60128c8cc48830c02494fa8a1261006a3969008d361150451e022a2c30a4875448930c02514f8808a9b8c2a220d0008f9204c34166639020126a8d612a900242da77c667535f51a4807c4ea6d66349006649020122a7d54404654619c9189d4510069b1318100fac946624609d10233a2b2b4159184883da55d4049c102619cb780959204c341609c4467552b2b40f911548b4e34998e40804aaa715091171012336ae20133a304a89d4244584048cead0047c90261a0b900958204c33962301b24408eaac4403e8851993888807c90a33291]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 4, 3, 0, 2, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 3, 0, 2, 3, 3, 1, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 2, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0x54bec054bc7054baf023066002f83002f84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0x2c2db92c3c0a2b30a72957b90e49c62756df0a468e2756e00a46b1242710224af9224aed224adf200cfa1e27871d2a611732c71a2a81192a3b1732f71527a5132e330933131045960933b309345e0933120e49cc0d62990a46e30933b10a46f70933b2072a8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (35, 0x2957a34c0ce04a5f3b0e49c7421b8e4826a0460263450b05421b8b1732734013462f03273f1a652755dd3d45063b0f890a47130933b0340bbf2755dc340bb53844c50a46db3012a72f032e381e370a46e237607f340bbd0a68143315c30a471a0a46da3012aa2f032f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (20, 0x5222855114ec4f32794f32da4f32f94f32854f328b4f32fc4f33054f344c4f344d4f33064f32fd4f32864f328c4f32ff4f33174f34644f34654f3318)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 2, 3, 3, 1, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x54240354240456233a542535)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 0, 2, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0x5a0bb2580b6c580b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x5e092f6208e35e092d5c19e41e0ca05c19e05c19eb5c19e55e09445c19fb5c19e362090b5c19b21e0ca25c19da5c19f35c19f760014c5e09425c19fa5c19e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x2b30a32957bb275730724db1275731275732724db32757336f41086f4bf96f52af6b2af36b3a106b29786b291a6b291e6b292a24270f5c38506b2923223dba223db6223dad845272223da28452796f4bf86b2af05c38315c381f72326f8332f3661b23661b12661b20661b33661b345c3833812e7d5c38347e2bcc5c38327c2d047c2d947c2d956c2cb46c2a907c2d067c3a417b279f7b279e640b0d7927cd79279e6c2cb96b292e6b3995661b0f640af2762db8724dbd7234617245757075b76c2cb86b29286b29276b39916b398f661b09661b552b30a42b30a57560b2225d3e225d387560ae225d35724dba7560b07245727560b1225d2e724dbc7245747075da6f410b6f41096f4bfc6f4bfa6f52b06c2a936b2af4693a05661b10640b0e),
      (13, 0x724cfc6b291d6b3989661b75890a066b292d6b39942c2db5724db48754b36b29266b398e661b64)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (47, 0x5a10a9975a7f9458f0225d3ba31b15a83db1a604117e1b15a50fa4a31b14a02e8f9e02fb7e1b76275607724db82756086f4bf43b0eea9d7812225d01724dc09d78147245797075c46f4bf76f4bf56f52ae9a0165990f1d9759bc94590e225d12724dbe7560a77560a86003958a02e397599d94595393698a580f1e917a938e607f8d65a53315538a02e58a03bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (58, 0xcc2277ca2275c82198661a96ae0aa12b30a6c52f9cac2e865114fbc657a37560b3c52f95aa2ccb7560afaa2cd26f410a6f4bfbc30e43c13a38bb2842ac2e807560a9bc10a9be0ac8bc1ad6bb2843b72fabaa2cd79d78136f4bf6aa3a39bb2846aa2cd37560a6bc10a5bc1ad5bb2849b51b83bb284abb2847aa2cd6b86929b72facaa2cd9917a94b51de0b253f4aa3a3bb10b10b10b0fb10b13ae0a54ae0a5aac2e87aa2cdeaa3a3caa2cdaaa2cdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0xd122bdd122bcd122bbd122bace0a6a001599)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 5, 3, 0, 2, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (11, 0xd4093ad408f8d40913d80ce0d80cdcd80cb6d619acd408f6d30b99d30b4ad30bbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 5, 3, 0, 2, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 3, 0, 2, 3, 3, 1, 1, 0] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (24, 0xe20945d80ce5e01789de134fde139ddb150cdb14fbdb150ddb15b7de1543de159bde155adb15d2de150fdb1688db1660db1689db1661db15d3dc1553dc15c3db1677db1678db1598)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 2, 3, 3, 1, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 3, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0xe40a14e40a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 3, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0xe60a14e60a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0xed0a8bea0ce6e80ce7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 3, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0246
