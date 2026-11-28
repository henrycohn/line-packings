module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2323

private def images : List Nat := [
  0xb1a6c83aa022923a0aca82240231e703846611568491471aac942e022923502d47118244a27754804cd9030956702d311a04626ab1a5d79d5855c0c07d0808d94811993122cf0115469e330029261142441e7002543090453e0d3399310096aa55140aae942e033165202ce532823426904a173090aa3da505ab3119cc8a5658a84861016a48cea01d0b2882349898a8809d988119d53399510090ba55303ab72326682d23b284861014940cebc80482054530ce03a765118685523ab804bc0d362848012963090c5464f9500482056530ceb3804ac0d36284802a96309046464f33a15200569ad0d12212200d6a35cb50a4865a80341e540af055240339a540a5055a80339a540a50552e0339a5202cc92a8233a295504861017940ce14a17200c8a35cb00a9261146442cf5504861016940ce91a88742e0129a50308a71856a491075804ac0d36284891a972004e82d0d5304871016a48d090af052280339a55500492056638d00284861014940ce0480482054530ce952ef0090a89da50104ab40ce6511201848b308e84954010d0b284c7491483804bc8d562848acd961a5c78a880b38804cd903095412004ada12530ce03804ac0d36284812006bd1528388c010c29d9cc52215010c2aba0c52257558487100ca48d02018ea2ac234269201547184cb491074004bc8d562848011429b99032297011428b28e32257a80466114e84916700466115095116a29028b2c401a4f101449191073297000466114e849149808a7184cb51107008a8184cb5112b008a7184ca49100008a7184ca491003af511a0c9a565a020e408ca232578a804a2056638d2051f722a28934e3052ef1224a89da5ab8804cd9030956a280492056638d005a752322672d2301848a309674152010cea2856641121215681812a308e0308a8184eb5112740804d5923095612004bca14530ce01046a3156741120188c9205075954038804cd9030954010c29b1d4522161010a81a4e232970280492054638d0011428d18e322572004ab38d46491001048bd192540ce638804ced03095401046bc954639100088ab38d044994012f511a0e9a56dbd4807c94811991012d3119cc8a6aba3c808d94811993bbc0492054530d02023762a68a3ce3201f755228934e395c0482054530ceb540482052530ce7dc808d14811993ad8807c94811991012ef1225489dab03c808d14811993054807c948119917d00492056530d0202b763a6682d23202765322675523012f11228a99dedadc0482052530cebc8807d14811991048807d148119910540482052530ce000807c9481199120048bd192540ce20046bc95463910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x8c6f809251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (27, 0x624380b8a05968b721e38dc547944a4e369391342519d8465dc484a050f1c6d1c28143433b05807c0c01661601f20e03e454f288910e00a2ee2202dc83889a06940b0a2ee01004981c07c02000b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 26 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0xf633d9d46813831bc6f3708d4926999689)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (51, 0x929c1926554bf0b127ba9a2f9759deea74bcc6ab653b68ef6ef57cd922e1d6775c472ac5c25cf660b85f9c6f08b2d433d1b05c7360b8d6811a0d433d9a046933007a653b66ca76c98eaf330c1585f364ebe6c9570eb4ae1d685b9c3cb2fa7d58b852b170b379b6eabd6f4de6c3a9c72851bfcc9c3420de6bc26dd624b333a6f371125df4a34727450794852bc9020129f8336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (80, 0xc348c986918b019a4dfe8abbd5d0576cd26e54325a4bd3b4963d72b9ead8a295a2a2c92bac964da8e3e697d8c707ae522c6f3702b37c81bcd90a89a5d2b543946aaed5091e379b01542362a2697d1b6a34dbac89669e0de6e353b8e8379b2a8a0f3212d69d25ac5a360a34966a685ed9d1b6a4a17abf3c08fa74081c95d62379b8335d750de6c94c54e94dbace6f36fe5fb1d9bcd8f95aa82a36e1546fca270d0b379b0c6f35fa4aeb1c95d6590ef471f34b536eb2a6dd638d32da6f371e21e01234a708a07949669e4de6e2c43c1a379b288a0f2e1a554c25adb82b70b01361936eb09f833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xca208b692d06e589f5a28f4c92cad8d349f11e9a572973)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (69, 0x6e376c153939cceb4b3270ff321e1597bb3ca1f0324bce2dce21d24ee5a252023e695da285fb611e7993d2ad1453710e9d65657ccacaf724bcdf01f11df2e14ca76d994edaec6668dc6ec22a72797ce19af9c315f3864b870cd70e17e89485daabcdb19a35860d1af9d695f3b26be764570d93ae1d935c3b1facfb335a10fe64e1e5b9c44b7388d6e71057296f597d5cb2f89565eed64979dc92f3fa876cf50edb6a1dba5b9c3fa49dcf44a40ea32bed24ed1a2520a3e696674805ae52c1993d2f327a4d7296c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x3b8ea3771d45ee3a8814578428aeff88d10d12bc3a2578b44af20515d80a2bae14575bb8ea38515ded12bc7a2576344aed6895d9153a8814579054ea28a9d470a2bc414578fb46886895dfd12bbc14576428aed6895d6080233d604182008c740106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0xff43cdf8a5c3eed55f9c804aa11d354238aa84745508f4f9843f42f4e7dde9a50bd36f59e9342f4dfce402d0bd38)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2323
