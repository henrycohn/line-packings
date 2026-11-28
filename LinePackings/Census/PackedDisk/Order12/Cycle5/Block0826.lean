module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0826

private def images : List Nat := [
  0x127161854521d650af161012419d501135b41c2532674d40474ee35b606509f1bd10401a4d4cc04646e35d5c650ab37101641a0db444022a933bda87d0486de478a8808dc0454aa77b5027d40454ac76c10250a7161014419d650af37101441a0d33af240814611519a404646e35d5c6142ac200d2b396914aee200d46c169142ac200d2bb9693324810096a2a2f71973a5a00121a533288100969aa2f8a40465a635d5c604e365118eaa4671327030094b392b12aae300968b26912a6e30094b3229332c81008eaaa71332881008eb2a7193c801228d3c6ca35144009126d9f133aca10090ab13333a8a10090b31336c402452ef3cd4404135611c695d6371af361010409544c40464ee77d142ac44022ad33bda8122f57181251191122b7718125119115584019d75cd3104af0309147b4ab05608119d69acad35c801228d7c66a15606011d69a56d046ac22a7679c6935902011559c5ed35c80122556be2a05e06122547b4ab055c612212bb4ab354801224d7de2ab2404646635d5c66240474ea35de0635902011538d1ed159c6011948cd2b0550233af19acad35480122136ddea35984009547c66971975b4240121a505e6c23ab05a4678a40464ea35ddc635184009527da296444022ad33be880562a2326eba46735c8012a8f8cd2c15c80342ad5a66e1548033a775a62c35c4022a938bda834c40232d54c5ea14cc0232b78a56e74c04626a78d94235c8012a557c52c98ab67100a41a0d99975b3a00121a50458455a7479c6903446856eb2be48a8af37100a41a0d0248cb4e233be8a15404646f34adc600ab37100a41a0d01973a3a00121a51548033acb4ce2c14c80332d54c5ea025c465a671aeb099af4610104094f15480342cd5cd2e14c8033ad55c52ca9a76610104094f14c0672ea98d98435c4022a517d5a814cc0232d14d56e02404646635d5c601a75610104094f0444022a933bda833248100948a9f73320810094929f7042ae30912bb4ab332481008ea2a37a440255a6f3a58460ab37100a41a17132d03008aa39336bc4895e878a880332881008e9aa37132b03008ab39331228c30090929f712ace30088a323312aae30088b323393c02452ed3c544122f37181051194122757181051196bc4025526f3a58401a76611c2442ab8bc04552e76c90271a756101040956abc0244aed3c544012f58184c5224f012b37184c522173428a20056921af730699da8022a277c404552e34cd8620271bd188119cb409afbd24401a0b73069ac2c022a678cc0453ee34d5869d404646e34adc6012f3718545220d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x15d6002c440039c000788)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (36, 0xf1dd01eb45c343d3878ee00f1dca1e3b984532487ad150f5a2c1a2ac434559868ab00d0f681a1ed8343d98391470722940e45201c8a58391490a35e00ee68c25ba983b9a40773440a351c146a4828d4c051a9c0a352c1462d828c5d0518c00a31881462f81b76b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 5, 5, 4, 3, 1, 0] 5 20 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (19, 0x283550506ac8a0d57141abc283570506a90a0c551418b42831604856c890af81215f2242c8048590890ac4120ede241e4c483ca890b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x121c3c243898486c4918d8f211b2c4236547f1f60e638b1a30be3461606720d0b983e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0x2b158e562b18ac565158acb2b1598533a40a58f094ce8f2963c03461b068c3593cf7027686a4a61ec94c3f090e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (24, 0x3e3d66787a0868a8b8d15ae1a2a8a747bdc94dc99721dc38431a3f8fb4df1f91a6fd133cf1662649868c5818991f2e5ca24a6e1068c510d18be19d24e5b9e545cc25129887)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (94, 0x29cb6353935aaa931d511f6e9ca33539469a728db4ad16e5675749de4e9e6cdf3a613a860a0c9de06a3d9d547b3ae85d3b50ba737e6a5d3cc082750c4cd1b2898265f2e85fa56756c9de2a904cf316466a3d66047acc48f59911a7d3a2cf4044f3a07c3cc10d8439f0f2b41d1e68482e3074769f0f1a40e8247c3c6cfcd479f0f193deb1578b816ed301de21f4bb2a806ed9ead5bd69d1564b56f5472d26ee2a845bb67a376cf36adeb2d5bd6db7179356f556adf5acf4329a29b033d0cd657a7ec5bebd822f12fb76b5c0a5ab4100162743ac31d058218cac2d41212292ae4bd53d09a8ea19d20fc328678a53d0e6a14ba13749ca745534dd2709437b121dd1a283d3471c568a0f3d0c2712002f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x5086b0a10e3141de75e3c8ab47ae568f5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (73, 0x63cb8cde75759f2feb3e5fc88a65bcf97af9f2f5b768be6ed17ddda2e9bb45d759827ed3044d88837acc1b359836eb306bd043bda8863f3242a65e756cc90a7a54d573e745609d42cc90359f3a234172b682e58d05caf9920ff3e72966483ecbceab60da02e5f5de3a97cc752f792e2471d4bf63a981c752ff88d1cf09a321a6f6dbcdbb869bfa6eb6eb609d32b2c9477ee716fdcf9bf3633b2c945659244674930ce928b06d0372fafef3590dd6b1ab5c6f16591d4674975cbeb3b6d9996db32ecb1bc596427b5c6eb6590986749558367e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 5, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 0, 5, 5, 4, 3, 1, 0] 9 479 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (47, 0x1ed3f37da82d77c590f69f71ed414bda2c87b4684f5bf3fc17c9fc6fcc78df9fefa0b5df3f37be82977cfb8f3b3cbd97e53b2fc9f65fe6ecbfcbe37e73be4c2f7c95aecaabbd4d463a523513cf4e299a624f3d34a6698732109e4237bc51cc094c3bf4a469e2a087c5410b8a857f150aee64207c846c3908d171472c173079c542c78a859706faf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 5, 5, 4, 3, 1, 0] 6 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0xac6237c0636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0826
