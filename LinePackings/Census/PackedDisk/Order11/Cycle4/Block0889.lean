module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0889

private def images : List Nat := [
  0x33288100917aa4244080339abacc4e9900662d31a0a91200cc5a5f2122460114d7d22285480339ab9a584026ae808d25b0d051002ac90f019ca20053821a2440c0229b593ccc988045263478191119d54cd65100d382094629e2201f442a0664df460d31980cb2d40472046929918008e408d453260011c811a4a6444034dc82518a808807c90a819948998a200557224694002450ad7a8c0155cc2490a8c0ce92040ab08a60093718545220c3394400ab044942430803560e9c68f0115219da8651c34c66032ca683802448ada2940241023518e9c00472046929948090a200d373293011c811a0a6520245184049c65808aa38c29410d8900fa4946121af1228c2025032e2403eb25184868a6b019d42a62c14aa60114d7c5201224c2020e32c5099804536af49a931008a4c5ed152640198b4c5e09ac46755256c048830c02564a7808aa30c29410e1424e200c8a3562849840191472e12a900242daf39994408049c54f12a4e30090a31227518401a135a44ea28803426c4821271848551a504e88119cc8acaf012b24094c342640468c5184878a923008c53e29a101193146121ee20133a30c254640255e81298681a50200485b68f5091471012819ae012b38198a121424518404a0674804ac102530ce955e022a033b50a012af40a4c340cc720402566a8a804ac102930ce8d5e022a433b50fab0698cc065940454986156087526c1a5f101965655c34c66032ca272186012b05480c238c244950a80958aa4f434e39d0516180e4114ba8a6e302082317404dc61308884e805b8c26111004c515980e4119198a8c301c8228131458603904552408b0c25110e1200d940ca23ab362404754e35c04a4388034a0dace290119538d6e48e705d5c7610040323454cce48c0625102539938a202ab4c09288e81a440090b6d1e25218401a50756279a9f460d24019cc408049c55448e2eacd8751012850801216d79c0414e8e32910680c49204a732919a620232833bd42429c60125464510155c60494461a006d102711539c52023aa71ada020a346194874cd0036481388aa00449b8cc42a9148e8e9c5875100ea8a6b30208230809bd94899691901453251339232028f54a2662471a026c3094443a751458603904552628b0c07208aa44526180e4114e81a48102ac229943288014dc883aa29b0c08208a740d4508126112ea9a081026c2284803e8a240cc989007c94481994,
  0x24428c2024e32c4884944055c66008aabd02930d00115582052619c24398401ab35c4cca288014dc88090e51006acd9133a8a20053821a6752081026c228046410234a8e5808a72046951910114e408d5932343314400a6e440c014eac2410a7c0cea28409308930053a3090429e99c404650677aaa67410204d84500c25ce8e2220d300519b08e42a8600a34611c854846036488288ea80c25d5d02224d6009381854521e201ab2411cc5461491006721ab189d5200cc5a671009137181051182012747190a646602560613148782123090e551a51290e30092a322201a885120e64c40356082398a90804ac106531d3100d1a288873260129f23208ca46824308034a0e580ce820409b08a1cd2c8d1c55980663942012b34c4403564a241cc499d050804955891220e200d2ab5748a40474ce35b5d348090a9c6b6808c9204a752271220c200d2ab9738a404650677a8068494243aad2a0d092840ab88c03a8811a0c9acaa1218401a5075640241023298ea82543091053da5980957184c5220693402450af8aa8024dc6131488028f119934c5659090a200d07328665142011d34c6334808ca9c6b74048ab4c09288e700958184c5224665102011d3545934808ea9c6b80e917266c3a8808091571812511919a404754e35b450a9006735699895261804abd3133262011498be82550c0231f14cc15988d06a5657ccce51002ac10da10099b1c23416665142012714be914808c99c6b719911008a4be92]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35560 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 5, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35561 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 5, 4, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x20b4648b5605482d1440c21e42328e89194748164396324b9724b1a21098cd88ca2aa4442f222217a0c92e704ed35042603713b4d509da6a482d1942d583220b451810877416504e3f362e1138b20c1992878b3843b7e3c15ace10b56bd456b23e0c28ea1c15f68d8d6d816503c3537541925cf0a1c6dc50e50e2e81961740d10ad600064973a227163182f86889c7ac5d03322b59be16af810ad6464084fe20b283112141e0a1c6d8425f5c24284413b4d3884b35048508a22716510966a87861743c2ff41d17150e8b8f824404c1222ee0910340d0b7b8605ea02c1a30160d940a058b04c2f142216020f0a5b011833830886c045f680b202e0117da81086c80460d00c2bfe0614780242f50165044090bd701179c008be900ca9d8022fbc02139d808bbb4005dd4002eec),
      (5, 0x4f4bf226b6021099a6094d192466c01)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35562 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 4, 0, 4, 5, 5, 2, 1] 7 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x1942658c41dc00c28ee2c0d6018434e8be15fe5d1b422e8db81606af4b434bc5d1b372e8da69746bb02816365a1a902c0d7c9606be0b0357e581abe0a058e0502c7cae01fa130bc82a858384c2d80a60080500a5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35563 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 4, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35564 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 5, 4, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35565 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 5, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35566 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 4, 0, 4, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35567 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35568 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35569 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 6, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0xd83e726c1f38360f981b07cbccc3f386a0ad1340f991a07c8ccc3f62661fa8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35570 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 4, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x1d4b8d4dc52a26e29503710f61b887accc467272336738952b1b882ccdc417a6e20bc3710381b881bccc460a662306)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35571 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 4, 5, 5, 2, 1] 4 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0xec3ff06e20e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35572 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 6, 4, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x3d1c3e9e960e4f470ea7a583c3d1c3d1e8e1fce466d27a3f454d9b539f9a4d4fc92787a5f6e3d1f901e97df4f47e747a58203d2c11260ab4cfcd2087a5e3f4bac58a509711282d82920d304698ba2409e4cf255de8d31f54793b7a34cb951a65c48b14ab4492e321c4bc8f47130832e6942b2f81e8e235065cd08565f13d1c4aa0cb9a9026e26792b3d3f24ae1f16fd4f47f22792b3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35573 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 4, 0, 4, 5, 5, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x1f9a4b970190e7c5c073f24a22d09a5d684d32b426955a1349acc368d684d62b70da75a1359ad09a7d684d3ab30da65309052c06a0d603340af0d3856011a2ac286d5049868d3282469941a34c9fd16295e8d328146993f22c52c14c1414a51a44448b6221c4bd0f4b0807a38833d2fcd1e8fd85461378a30f8f3d2c1f1e97e59401472a00ad44f24d21e8e2193888e07a3f73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35574 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35575 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 4, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x752e363a97219d4b914e254b0ba25653894f99c4a910e25402752e4f3895369c4a82cea5ca4712a97)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35576 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 4, 5, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35577 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 6, 4, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35578 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 4, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35579 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 0, 4, 5, 5, 2, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35580 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 6, 4, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35581 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 4, 0, 4, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35582 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35583 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (70, 0x19c52eacd29c4631a58b0c699d7c1580cd2094669105b5c7e059a4758d53703618d3b2f82b797c16febe0b8b699a1bb38a83d8c68d4cd22226811d99b8a5319052c6c829646690581b8879d9043f8c821fd631195b188c958c4654c821f46311983188cb19a5856c33a063919a9338aaa58c6956cd2c0f631a563286a30dc41626e20b9641062b20830990418c6e206b64104032082058c45ecc622f063117ab2081e18c45f6c622f762935d31499018634febe0ae15f05c0b042c49821622c10b3760858ab042cf182171ac10b925f05432f429717a14bebd0a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35584 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xe60ab9720b3ab887cd5c43e6ce21f34710f99b887cb1c43e5ae21f2b710f953187e5d8c3f32df0bdb6f85f2b842dadbe17badd00426d052e368297db02b2ed81596)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35585 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35586 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 3, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x11261f18921583f895e6223ed50e406378a0b2bc505b21a7cf90d39dc78a60c42d2b4212589af141694c1a8d419c751e282c4f14171518495c1151312e6f390359a67780dabbc078a0051fcfe28197e2cbbbc4c609e2631afa122c7c05bc2c06a3d60334af712497898cab40d5d9461612982aca4b9cab3d0fa1de4f9baf1318877814b3b42e11d458f6e92369)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35587 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 3, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35588 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35589 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x681efb340e6699a53a8cd29bf669048b3488219a53b70454498db8ef334887a06b34b0359a481acd1d19a3128ad1874568c24babecd0de9f9a04976cd2c284c1561ce21ab19a580b4065bf9f2cd2cf2056676df649758a99c4353340f7d59a587b1e42b28f21a1cdcf3423c642b372dfe9a0d924cc6cc59a73eccd39e9669cfdcc0d5ea523e892e2d0f9716874b494be54552b291f3c930595c9153e64292cd1e43468db6c733488659a442ed023b28c0c6248d981246ca9123660390a4b248d950e3c8689236600669055b3482a62ad3df1569d98ab4f748525ae2ad3b11e43458ab4f6b4091f5a048f71c31398b9fe3c5d0f4a370bdccd2bfb6695fbb40e866306d609b369e4d9b4fc560b062b05a51582d18ac1604560b422e7f831582bf8ba1e74560b3da07842d03c1f),
      (39, 0x47933199a5386cd39ec669049b34882a9e31eecd23aba62a84485259636e052cd22216811d8c8d6aba4292c7235aac669057d2976ce4292d51568dda1bd3ec85259e86f4f8d0247c68125e3408ef8e466a9173fc68dc368334b039a074309b36a6a52f0952976d62e7f813c8166a4423845cff0a710e74d03c20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35590 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x5b0426eb2b549565962b53f11d88f65ec47b49623da5b11ed9d88f606c47b31623d83b11eccd88f6d6c47b69623d82b40b3f2c06a11603343301850b381c7d805ab6ca243b2d251ab11744588ba26c45d212d253eb11749588ba465a4a6ca51a48980c38d805ae6beb0e3214968a1bd3db4092e2b8c7c9173fc49c43aeb40f7ad461338a30ef6ad0789d683c62b2b3b35659818ab4f648525b22ad3af1569ebacacedd59660a2b059d173fc38ac15f551f3865c74652e3a28a91d0a54008316033315003ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35591 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35592 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0x19c5426cd221b6811da60cbf4d9c5421235ec9669056e147dd3065faace2a128ab49134091faf4473ece2ab26695ff45ce83268353abe0ac24d9b4adfcbda2dc5cb31737f9c02af25f20622fe5ec6ce2aadbe40c3340f08af47247752866b7172adcdc732e03b23781a8abb943f338a8522ad243752868671559dcdc5eae03b1f701d8e60858a5b8b9699c542ace2ab5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35593 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 6, 4, 0, 4, 5, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35594 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35595 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 6, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1900a9cc98fb0e505adf282d21931f71c7903763c87ab1847298b1a3bc805a0ae09d9f1e529f8c391cc58d31624292312169f870b88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35596 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 6, 4, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35597 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 4, 0, 4, 5, 5, 2, 1] 8 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x19a0968cd04bb66836a3384bf19c1705cd0681e6836172e1cf3970e38cd04d8e683ca3322601970fa5cd04c6e683aaf2e1cd1970f66cd076d6683d673225eb970f54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35598 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 5, 5, 2, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35599 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0889
