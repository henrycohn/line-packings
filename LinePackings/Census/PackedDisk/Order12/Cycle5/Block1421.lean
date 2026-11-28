module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1421

private def images : List Nat := [
  0x55080959f148ced55880a323348cef011d61190b6d651a4880b29f148cedbc880a29f148ced754809b13689c6b95c0440a0eaada7202d4629c71a6702028a659c71a670202f2551871a62ea480440a0ebada79580440a0eaada7758809b13489c6b10254321cd2aef1a28482018ebce27102d03398b2a674011c6b327558d310120663ab758d335580440a50ab5e7700c2b42ad2ad33b8e29ac9e60114d88e69bd1e60114d0508a3098eb4e2912154010d19d9cd14112010cfbd18b15156010d14cdcd122120188bad98f1020644a8b2b5f614112301ccb5565342570088d7d14935a150088d7c9496ad23bd60e200d29ad23addcc200d000948712d13cead0104a71ad06d66914914301cc8dd6581802b3aac9a5650114c30a127dea9011cc119155de51bad236d60e200d2000c2742ad2ad3302d236d60e200d212257010cf8d18b01154120cf6de139ad23a5dcc200d0122150188b9d98f01196119135d60faad23b4dcc200d0008d0231554cecf92880bd1f148ceda2880b323348cef009122298f3c6d502d23acdcc200d0008ce512934c6ed62880a5a3348cefa2880959f148ced02880951f148ced02880a323348cef202ce6514919e32ab80481ae89356303a76231433c68801296120cf6ae139500440a0ebada7b380481aa89356302a96120cf2b61333a150088dbc949122120188bbd58f58e69bd5a401a0f48ed1acd64019cd48e71bd564019cd48e71ad964019cd202cc5524919df0550482018eb4e2714a170188b4d58f00a922298f3a637550482018ebce2799ea98d9e40094d0308a309d0bd6697580481aa89356391a970088d7c54953048201d0bd66798ed14d564019cd5500440a50bb5e7028482018eace270480440a0eaada7952ef120055c0cc0104a81ad27b6a901848612d47c66b010d050ad46be698380491ae8a3563acd964b86034165b38809b13489c6b12004b42ae9ada70380481aa89356312006a2aec9c5e5010c2b3a756ad31010c2742b76ad3355848201d06d6672018e55a8919e3220154309d06de697400491ae8a3563011427327789d35011426523779d33aad236de0e200d210144322578bdb500046229947c6690008a309d06d6690184861292bbe2b010ce50a92bb629121563020e9d5a50308a30a127dea974080ab13699c6b12004942eeaada70104662a92bbe290188c40a548beeb038809b13489c6b010c263a76aad311010a34a17795b50280440a50ab5e701142a323779d332004a71ad0ab66901048a32ee9ae27638809d93489c6b0104692af0ab5e90088a71ad48a66d00080929f148ced20048a32ee9ae272004692af0ab5e9,
  0xb9e917c9a40090b48e919d964019cd99ed57c5a40090b33802b326aa45252018a75a7138d35120c0941b6aacaf34040921b4bbcab33840ac172bb4a9010c2a32369ad2f5480440a0eb55a712080a29f69c4ed2028a65a2f38d3312080929f4bc4ed01102929f6ab4f1acdd65c0a0121a7101c644255595b71014444a1779db512804822aeb4da70104a71ad0ab66910144822b779db31a6d38d1e60114d349140088f8d98b50880bc9f48a4ed30102b3a756957134a161014c4d5e530102742b7695733018483ab348d77548482018ea5e27a0144bc9ed38d3179e91bc9a40090b88e69b558e3008a90144ad9ed38d31548482018eade2760144b522f38d339280440a0eadda789ed37d1a40090b99ef14d58a1008ea014465a2f38d3348eeb9d5d03008c0088a83ad33a6ad98ea98dd8e3008a55048201d06de6748eab9ddd03008c6014475a7138d35001446522f38d330280440a0e9d5a75500440a0e9dda75300440a50adde79280440a0eb55a77300481aa895d63a280440a0e9dda7b4880a29f148ced01257120cd5d5d195080b29f148ced00a162214d3be930384622994bc669a8eeb4ce260118f502d4231c71a670702d33404b2b51404880a29f148ced00292229871a62e00254120cd2add189e8f9d9220118b48eab9da260118f819d5010499d94d81a570088d7d1498be67b554c2004810248341cd2aeb601046a2af26be290104662ad47c669201cc342491aef454880bd1f148ced54880a59f148cedaad23bcdcc200d00088a71ad14cead]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x8c67b0746810618de05cdc204924d03968902000b0118df009251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xea7060ecaa91c0b121ad4d11b5d671ad4e919c6ab186cc1175f9c16845915007a05cdb714f5bd05cd8713c72812dfe6110d0805cd7810dd620f999d05cdc40ebbe90d47270c83ca0b4af20a4025098336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x3ea4643ea4623d33493c68ab3b2e823a3349392864374bd3374b1e392e7a381452372a2c265d643636a324cd2f35c70734291605cdc033ef9005cd90314d2e27d50e12d55d32091e05cd803208d8314d2f2e36a310dd640f9a7805cdc630b8e805cd950c83cc1f5ad32f5ac52e30512f59a92dbdb32e36a42dbd5f2c023e2b8103265d6205cdc12a75d405cd922954e910dd6705cdbf28f63b05cd8f27d54112db8512df94110d0b05cd8605cd7e265d63265d652577a324cd2d10dd6510dd6323996d05cdc7213c020d4a702203ca0f9a7905cdc5213c1a05cd940c83cb204aa91f5adb1e5b851d4d8610dd6109833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x421045374b4139313e3728f4419656404d273f3d34342973)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x444f4a3728a6450e9d24cd2b37285f3808f3444f4b444f4934296c24cd2c434805342960)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x4e13425027555027a34e13435027545027a24e16af4d3dba4e16e64d3d374d3d6a4e16b24d3dbc4e16e84d3d384d3d6b558866540f4b502a2d5027744e16ae4d3db94e16e54d3d364d3d69532715520dc2320de34b02483ea4674e1312519452502a2c4f1c774e168a4e16e74e16b13636a44d3db34d3d5f4e16b04d3dbb4cb12c4700da4b023e4b024148182b493d3f4816f24a16e1493d2a48182c4816f647011c46033647011b46033e46033b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0x504aed3728a5504aec37285e605ad66c5aab34296a605ad743480434295e504b423728f56b86fc3728a73ea46865313e504b41374bd4374b1f372a2d6a8aae6905be3728605f49845f498532092a2c0248504b1f504bd468b1d13728f3678aae605ad466a9703429713ea4653ea4663e9f9d652e7a504b1e504bd3652864374bd2504b1d504bd2649c77638dea62aaf3619f9c6059a9363051605ac5605acd3429145f49595f495a3209224b03b12c02415bd98f5ec0251859cf28c6b45d46ab1859e91859cd1859e5110d015c9044185af25bd9905a3d2a265d6159cd86585b85585b8457045956045c09833b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x374aec3727a289aaf285dad388ecd62f5acd87312c86a7a986caf2213d4c85dadb84ecd183142081296b8214aa81296c81296a8214a95028a65028a55028a75028f58314238129728214ad8129738129718214ac5028f45028f383148783141f81295f8214a881296081295e8214a750285f50285e50286083140c8314898314228314888314218129158214ab8129168129147f17727f17a38092657f17737f17a57f17897f17a47f17887e3e987d8e9d7c16565188f37b15d37acf4c7acf4b71296b2dbdba7597997acf4a37275579947873cd2973cd2771295f2dbdb9759798789045778f4b768989314d29314d2c7129722dbdbc75979a314d2b3727547494776e550e73cd2e73cd287247077129152dbdbb7009ac6f47286e55416dbe98),
      (13, 0x88ecd52f5ad62dbd6a374aed3727a38c6b232f5ad42dbd698bb1d13727748a6b232f5ad72dbd6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x7b147897147795179995179a9609899517989489ac8f010393daab92a97090c8043208e83208e23208f47acf492dbd3791bd342dbd3690c8052dbd388f01188e81068d0106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x9a9487994dc09a9488994db7994dbf9897a4994dc69a9489994dc4994dc59897a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x994dc19c96f29bbd3f994dc79897a3994dc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0xa894a9af2715a894a7a98de3a894aaa988e8a894a8a988f4ada468a894acae85beaa4985a9892aa894ada988e2ada463ada462ada464ada466ada465ada467ac8deaab85b462b518a988b4994d80a4d55da988d8a9891eaa495aa98922a894aba7b517a7b5183208b49d80daa4dfe59f8ced994d78a4dfe69f8d08a4dd3f2954d1a67214a4df93a4db8412df93110cee9f8ceea588dd994d7e994d86a4df94a4db859f8d0ba3df9ca0daf2a29044a159e5a0d9cd9f8d019bbd2a9e807a9d811b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x9a94209a96af9a93429a941f9a96aeb68866aa49849a94239a96b29a934362b517994d90b5ef90aa49599a94219a96b0b475c6994d87b375bdb27214994d8fb1763ba16cc1a159e99897889a96e69a96e59a96e8994d959a94229a96e79a96b1b0c727994d94989789)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x12dd3f994d92bc75d4b146b4a159cfbb96e1b0ca70ba1265b9f5c612dfe5110ced9d811cb775a9b8467bb71689b475d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xc90dc2c30de7c8b8e8a7aaf2a7aaf3c1968aad9f9dc19312c78de4203be9c30de8c5bc1a202706c5bd4cc45990c6bd2a9c982c9c96f6c30de4c5bc020b27a9c4598f9c982bc30de6c2124dc30de9c21251c01a78c1940cc0199dc01a79bf8b129c9773be196d9c9772bd98debd98df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 9 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xca9f9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1421
