module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0701

private def images : List Nat := [
  0x33993100954aa3748e8f9c6c76a880202ce5328684d2304a17309147b4ab05ab3119d14acad8a84861014919d7a01d0b2886931238a8809d98233aa933995100974aa7103ab7232705a467b284861012819d5bc8048204a619d503a7651190aa467ab804bc0cc50912012963090a8c9ed950048204a619d7b3804ac0cc5091202a963090c8c9e533a15200535a1b712212200d46b97758e696dea78b88048ed15d6677b08048e715dea77b08048e715d6c77b080202cc92a86745235504861012819d614a17200d46b96900a9261148859e75504861012819d799ea97c6c35b0800308a718549221775804ac0cc5091291a97200505a1af530487101491a1798ed15a6a77b080550049204c71a170284861012819d5048048204a619d5952ef009113b4ab0104ab40cca224f01848b309092a8f010d0b284e9228d83804bc8cc50914acd961a5d151006b38804cd8612a9112004ada0a619d303804ac0cc5091212006bd15071193010c29d9ca442ad010c2aba0a44aed558487101491a0d2018ea2ac684d2320154718569220d74004bc8cc50914011429b986452f1011428b28644aefa804661150922cf7004661152a22d1a29028b2c0349e5101449190e652f100046611509228f9808a71856a220d7008a81856a224db008a718549220d0008a718549220d03af511a134acada020e408c464aeb8a804a204c71a57051f722a3269c69052ef122513b4abab8804cd8612ad1a28049204c71a1705a752322e5a46701848a308e82a57010cea284c822571215681814611d30308a81856a224f740804d58612ad312004bca0a619d501046a314e822570188c9204eb2a91038804cd8612a91010c29b1ca442d51010a81a44652ef028049204c71a15011428d18644aef2004ab38cc9221501048bd18a819d3638804cec612a9101046bc94c722150088ab38c893291012f511a134adafbd4807c94233229012d3119d14d56da3c808d94233269bbc049204a61a152023762a7479c69201f75523269c6995c048204a619d5b54048204a619d37dc808d14233269ad8807c94233229012ef122513b57503c808d14233269054807c942332297d0049204a61a17202b763a705a467202765322eaa467012f1122933bdabadc048204a619d3bc8807d14233229048807d14233229054048204a619d3000807c9423322920048bd18a819d320046bc94c72215]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x8c6f809251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (27, 0x624380b8a05968b721e38dc547944a4e369391342519d8465dc484a050f1c6d1c28143433b05807c0c01661601f20e03e454f288910e00a2ee2202dc83889a06940b0a2ee01004981c07c02000b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 26 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0xf633d9d46813831bc6f3708d4926999689)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (51, 0x929c1926554bf0b127ba9a2f9759deea74bcc6ab653b68ef6ef57cd922e1d6775c472ac5c25cf660b85f9c6f08b2d433d1b05c7360b8d6811a0d433d9a046933007a653b66ca76c98eaf330c1585f364ebe6c9570eb4ae1d685b9c3cb2fa7d58b852b170b379b6eabd6f4de6c3a9c72851bfcc9c3420de6bc26dd624b333a6f371125df4a34727450794852bc9020129f8336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (80, 0xc348c986918b019a4df68abbc5d0574cd26e14325a4bd3b4963d70b9ead8a295a2a2c92bac964da8e3e697d8c707ae522c6f3702b77c81bcd90a89a5d2b543946aaed5091e379b01542362a2697d136a34dbac89669e0de6e353b8e8379b2a8a0f3212d69d25ac5a260a34966a685ed9d136a4a17abf3c08fa74081c95d62379b8335d750de6c94c54e94dbace6f36fe5fb1d9bcd8f95aa82a36e1546fca270d0b379b0c6f35fa4aeb1c95d6590ef471f34b536eb2a6dd638d32da6f371e21e01234a708a07949669e4de6e2c43c1a379b288a0f2e1a554c25adb82b70b01361936eb09f833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xca208b692d06e189f5a28f4c92cad8d349f11e9a572973)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (69, 0x6e376c153939cceb4b3270ff321e1597bb3c81f0324bce2dce21d24ee5a252023e695da285fb611e7993d2ad1453710e9d65657ccacaf724bcdf01f11df2e14ca76d994edaec6668dc6ec22a72797ce19af9c315f3864b870cd70e17e89485daabcdb19a35860d1af9d695f3b26be764570d93ae1d935c3b1facfb335a10fe64e1e5b9c44b7388d6e71057296f597d5cb2f89565eed64979dc92f3fa876cf50edb6a1dba5b9c3fa49dcf44a40ea32bed24ed1a2520a3e696674805ae52c1993d2f327a4d7296c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0701
