module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0223

private def images : List Nat := [
  0x208935e25100661153881e8119840090a79e3300804520ed83804545e06a04601002429a77c4460114c7a633791528812c3084c200d372d3112880345934bc440198a8a5f2791928812b309b240811228ef9a88013d0d3c6124080f228ed9c10203c8a3b40463e204acc2130c02454f4cc460118e4ae70730c024d235c0c2011487b650511928812e3084033a648a58a11804531e98c84033a644c58a6c942044893bcc0122447c54c511919812e30840332247c948100cc9922f520c0122049bd4c8494203c893b44022a468a58e1180463a295ce64541e04b0c212880341897cd881009051df334942034898bcca200514364f14dc602c8c8a4135119148cef140c024dc95b4c810092545ed32840249898bc4e300936452b8808e9896d321c40090c89d536c64a13c0449df36a8510112731002531f14cdc40094c89d338cd84024ce58c4c3009353e2912880349898bcc40090c7c55302046741656c8c40090c93d51320402414f9344c200d172e699808c899ea1204e300936262b110067293164a081009251ded3100253a2964e33710093356311006831697480c22a6e38d30110066222f5484033a688b08a3080453a4d440c012a4e8a48c61002449e75467161009129e71180453a2964c081009051ded6ca0813c0451e325100f121a7310024320f5480233a646c10a008d0991af428440198893d50008cc8926e4280233a249b50a43a12688ab301c81009351db11100672a2964940232229b8c85008e88a6d32046011889add042840241877cdc81009051db3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8920 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 4, 3, 1, 0, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8921 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 3, 1, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8922 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8923 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 3, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8924 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 3, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8925 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 4, 3, 1, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8926 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 4, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8927 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8928 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 4, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8929 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (17, 0x6c92f190ab85c3080022d04c0d31408a44c0d01104ec388aa0e22a4308760a680425e3307836415a1f02a56000899)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8930 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8931 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 4, 3, 1, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8932 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 4, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8933 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 4, 3, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8934 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (41, 0x25ac23a7184e9090096af0d2944078248e0dcf096acc25aae078258e0dd137a71cd294532ad6cc5e641909145c3022e0accb050a2c132ca89b02960509c8ef0a67d8968ef0569108c16f20c7f4746781408b04c0881104787464f1d1994746601e1c847464d1d198c7464e1d19907465f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8935 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8936 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8937 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (11, 0x12816f49326924c9f4234c114a9f473a5114aa1422a7d01a443ea3bcf59f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8938 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x1342b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8939 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (41, 0x14d7591e33e0259c72a1904749fc1d27f4259ce0967301e072515f38259c90967201e075515f3c641e5170bbc7470e14018c4c074110450a86cc1d1bbc746ea1e1ca4746d21d1bb4746d31d1bb8746e94e73481e93a4e734d39cd4170bb874b7011044c749e81d278c749e61d279c749e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8940 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8941 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8942 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (16, 0x4524f4642bd170c2964ee51408a84c0cb1104e0a89ac545b8c9c8df565a5d59698545b8959699545b90e1317)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8943 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8944 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 3, 1, 0, 0, 1] 4 8 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (9, 0x114d306479918eb5b5d424180c9f5ba5157a9c75d71856e944)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8945 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8946 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0x1b08ef6a6051a49b067132d9c50a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8947 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 4, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8948 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 3, 1, 0, 0, 1] 7 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8949 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 3, 1, 0, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8950 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0x1c40737101c5c406b6e01c5b8073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8951 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (38, 0x812aae44ebb8f637e2d07c00218630c038b71240087f8c2a922d075002201f00897a08f80088579266a21a0900220dd419387028a049f2813abe0986184431609862812e360985b82617604ff07f4811fd1f77c021de823b765cede4973765ce9d973c750611cc504)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8952 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (20, 0xa002ee04b14813cfe6090698241e7c8469c4dde110c49b3026713789b3035fd2039b3031e823a962356608e1962351d415495c64a4c0e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8953 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8954 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x29c194a7064e9c192a706129c183a706169c154a7054e9c1559f0f327c818a706469c182a7054a9c181a705467c3ce9f206a9c03f9f0e7e90548a20382880ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8955 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 4, 4, 3, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8956 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8957 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 4, 4, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8958 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 4, 4, 3, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8959 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 0, 3, 4, 4, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (30, 0x812ab6d4d2d84154ec8c4a84439ce0d26b23124e0d27b1327a30bfab23122c8c47b1328a30a99b243bac4c968c2752bb19bacc716b31c4abc71ea40ba7c0345e82a91d19e87466b1d19ec74679750652a40b7)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0223
