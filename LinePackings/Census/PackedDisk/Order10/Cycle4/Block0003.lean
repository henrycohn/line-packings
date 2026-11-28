module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0003

private def images : List Nat := [
  0x130c074d255c04c302514956e9808c5090f3c4cc201d348d7013080545277c808119527c5841100654a2f6a0cc740044cd424b5639bcc0240c4009d34adb0619d30095149044019934c5ea02046229f19b24d79e2a100896be279a840224045404674da830804849ab4b800120ce8acad8288093ce34b0024408c9bcea8ad239b4c02384874c046456602d238b4c02380a2020f38d2c8b5e79a840224440190a8bdb211006449ed5c04e440065cd8411006531317c844019514bdb262880944e34b802339845453330804741ab4cc0d79e2a1008902880644e34b8460120e4adb21180474d2b6c0c4009cc9a57004944121ed8198023942444f3708043224d5c0c8102126956e140c0449a57a8c4009928a56e138c084d656a2402314243cf1608043426b4b84c2015289de81100642a4f6c00c2284684de8308048224d5b8061208c9c5ea341cc00953490023388a9452c82040749a5598c400a0e9ada80288c121f3818c2011d09ad2c3004883a6b2b4040184a8bda8118044426d7a8002314243cf1018041220d7a802010ce8ad2c02848011d16980a10110795a6000ce12a2d2a008101d06956601002641e9598c8101d0695730204622a4f8b044019109b56e12880449e76c004008cc8a56e110067220d5cc4033a08934ab3080463a6b4c4c4009cc8a573138c0441656c8460110e9adb0009c43416d92080639533c502009843392b9c0d01010a795b212080532277c80440a5069dea01102541a77c804730d05c902935e78a480129c23024c4957010184544ef920485400474da601840821a55b8061010a795b0030ce0095149048740065cd849b5e78a480129023020e595b2009c623131928c040a0d2ae6e0104a321b38b9c610208695731014443ced9c006101c869571008c0439656c002301cc49570339920113150804838d25b50264cce009514904a01106835f271880931235c00c1188893e2a12152011d16980c228487ce06120c0839656c804309d05a66c0280411a0d7a04801944645f250880931277c15201046835e801942232299b84a30110695f274193224ea101422018e49e3233840821a55cc500190453db200880531277c0043098e5a632,
  0x62098e44173301c2611514cc4041944645f20104c42a513bc48028d093cad2014c408d09bc04128cc9452e01142930ce4c4c023942449b13004e511934c40460a4a43cf1100c8611527c4402218674d71000c44094f6c04850250334af12980920cf2c4061110e64d702018a3090f9c00671102545b220142930ce4c48060a4a43cf1008c49314f4c404129c66453300002200cb4b1b379e2a100891008a33a714b17348e2d3008e20048649f159880120cc8cd6e20048332515b8803384a8cda831002629e98c9f269e2a100895008c11a137a0c0121c464d7011006429ed9c0440194c4be70118047312b9c0c40098a8a66e008cc222137a8c2011c882e6c0008a119d16a0440190a8366e7091001193598403308a7ce087c5239acc023046011914ae6e11006549ed820ca10112795b0800ce12a6d2a013611c91ae06]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g120 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g121 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x2a59e05324702239b13ad0e08add44af238194800a478423a70822dc38363e61084f01f81ac3816f86c54f03290204148c2f99a8605ca0be46c1268000ca418523a40933f6116de41f1ee8363dd055d82088e14115b500050203290804148805987000222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g122 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x31d6e0640acbf52a86d0df2c575c0640a822dc29725340c231e063ae00c81696cbdc0014de58aeb4ac874954acd2994f42a59dc54b3c8d0a1228bac84fba884eb431341661a14264aa92c4af220523751fdd402109dc930320702db2363c817ccd089a1a10f2920be46a2578e87ad111007cb0a465a3fba847ad2a0e94831c47483667ec6850a0c8bd018637c17cccc5f98a0b7109)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g123 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g124 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g125 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x194a8b3a1d9873142ce00531b82a537057c6e0abcd02a11989c836e3a0610318d406a1a05433313a0652740c62a19840d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g126 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x5aa31eb26e156329a2baa5555d75cac437d445ee2aebad5494dea740a94e815a9d02d539d6ea73ae14ae1fa81c575117c4a04211408452810864f38d47329e118819a74b404d575e982a192a75c25d6d74a942892231924463a488c543b8cc91ae211c596a30a19340a788b52211198da1c50242e68a83cc49018df9ff37f3e68487acbf4f18ce9df19a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g127 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x672d70f550dde4819b0cfb4619f64c33edd867dcb0cfbb619f7cc33f09867dc30cfbf619660f05b25865973becc7619670c32cf98659fbb6a1d619688c32d258659d30cb4575ad3ac32cc5d15d7b0cb40672d94e7334d16a1ba74b31722d3a982bf92a75bb9169a4a9426e25b95c24a43608c6672d4cce5b251c5973794d7340a7a8b52757995126054f5e653ebcca81bb9322f329a5e6538bcca797994daf329d6ba534952849b64a436c93f6c118ed74a6daa3d9b4f24f69e4a2d3c941a38d9b471b4672d74cc463d982e532829d619f74c81eed867d9a60abd4a9d6cc32cbd8d5c430cb2d634788c32ccd8659e2f8af362348ac32d05865a330453c5f294abcca853029baef2355de46cbbc8e1721bcadc2ad),
      (2, 0x19cb5b3396b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g128 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g129 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x5619a6fb72f5632742baa5382544aac310d445f0412a1f5497e4a770054ee014099747db97f017301448422b0afe56150c7429e1f6e5e18dab95754a2636920e84dd288bde31b48e742651fe13bbfc2787f84f6fd0259fa04bbedcbe7cd402a22f99f6e603e6b9c512114f66ad9ecd5d288be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g130 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g131 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x21e3e1bf409586012b0b1f0e120694180d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g132 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x158603ab0abd939340fd025248b3648cfba858f610b1ebe163d8c2c7ae858f7d236df2163dec2c7bf858f79233ece163ddc5c09690a92d13c3d627879c782228b81290b1f0638d0442c7c0858f851b06663257129ceb68b812f14277e2787b44008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g133 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g134 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x9693bb345a5a68b4acd169499131b314a89b64a136c9436d9288db2515b64a336c9476d92832f223a5a566cac99f94346292223d24448a48890)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g135 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x384112)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g136 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g137 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g138 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g139 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g140 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g141 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g142 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g143 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g144 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g145 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g146 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g147 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g148 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g149 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g150 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g151 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x4db08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g152 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x13b029a7257ace42af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g153 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g154 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g155 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g156 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1646916b65a0d6cb46af17bd63691ec04ca578be4ae26df5b0bb6b25eed64be3ab17bb5568eaa4d23d44bdea793294c265695a3852536fa105db47b436845a0d15a45a1168d4068ea7c5f1cf4be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g157 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g158 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g159 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0003
