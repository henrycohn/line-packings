module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2604

private def images : List Nat := [
  0x35144009168364f7808aa5e234cd868808ca5e634adc6146ce30092551893288012297935f13288012255836ef7808ab46634d58635e08100946494f65e8a2004e341129808c8dea34adc635e48100946454f8808cb4ea34adc6a900244aed79e2a91002452ed79e2a34902011566468f15e6c300904514f15e8c300904494f1308033a77aad31b008c8cea34adc63100244aedabe2a02046756f3595b09de8a2004e3410d0288cb4e3548cef11006652e99c5eaa5e4a2004e3410d0184895eaf695708de8a2004e3490dbd64a2004e3410d0564a2004e3410db008a7c6634d5861308033ab75a67112880332d59a62f3100244aed7c68a5008c8cea34ddc631002442cdabe4a7808a8cea34dd868808c9d6e34adc6852f24080e3308aacaf04080e3308a011569c5e33b6886100244af579e2a7d2f2408103308a0008a7c6634d5860008c8cea34adc611006652e98be4a008cc8cea55ddc8008ce9d6e55b608bcab04080e3308aacad04080e3308a11804552ef8a66c04ab04080e3308ab808aa3e234cd866204022ad389df43288012257835f4a008cb46634adc68808aa5e477b5021518601150449f7b008a955e34c58614944019978a5f5a008ab3e234cd860410233ab3595b712880332d38a5f4151860114e4425715e2c3008e4495415e8c3008e4415205eb1718445490d3564a2004eb410d056f1718445490d34ad04080ea308aa880454acf3b60834ab04080eb308ab1002442b369dea14e8c200c8859cb04eb0408c4659cb14ecc200c8855cb04ed0408c4651cb1468a200c875993a9002442cd3be4a7808aa5e476c102828801225769df4a804885a4d3bd44146ca200c87559315e8a200c874d9115e4a200c875191012ae408d6929911228c200d2b41cba30698de460114f730699da8601151012f37184ca29100128e408d6929913428a2004eb490d33af240810a308a20133b31ca11a1520131bd18a119d39a404646e71aeae20237a2988119d3122f5718109288c122b7718109288c012f58184e62912122cc200d4941cb409afb524401a0b409b7a4a04019cb33a4a20054b410dabc0454ac33b60833ab040813b308aabc0244ae569e2a012b37185662910012f0408d4531d3122f16100aa48ce2022fbd14811993201f5b494811991201f1bd14c3091220233b314e30914012b782052530ce012ef92054530d0b30699ba86011511228c300968494f981757185661110a8a6b718178208c882f4618525110e58a75718178208c98aab718178208c582b3718566111000a6b718158208c982f1618545110e88af4618137208a98a36618157208a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 6, 7, 7, 6, 4, 1] 6 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (36, 0x15181222372c446e5068df1121c582438b4446ed8086130d1c501a37cc04326888dda111bb8223724043090086180d1bde1a368434710068e190d1bc21c172c34712068df00d1be410378c2c6f6058ded0b1bd61038a42070d840e2207013c0819380c2d4808640)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 0, 6, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (31, 0x48ddac64e508c9cab2234003272a08092a8f8b0f1b292a3652606ca490d9410193b4632769464ecd0c9da4193b323a35446cb650d96c91b2d54326cf464d9f8c9b3419367c326cc4746a78d935f1b26ba364cfc64d7d8b9aec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 9, 8, 5, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (60, 0x361c56627e19255649c3d3f4955b692ab21190892321664292988966547cb788ebd3e41a24e8344a10a4a5a0d1213863ec70c948e19261c32c33e4fd83ac3b0e168e9ead443b5adc76b5b4e0ecd1c1da5383b467076f4e0edd8e9d6a383668706cfce0d9e9b0dec361bda6c37b8c4fca189f953539b4627e20cca75189f872e235e5c4684b0f46959839282d54505b24a0b6514170c282e1a505a18a099f94135d2826be505c44a1075938e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 9, 8, 5, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 8, 5, 0, 6, 7, 7, 6, 4, 1] 6 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x154327290db75125f89e6b4130b792585ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 5, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 0, 6, 7, 7, 6, 4, 1] 10 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 7, 7, 6, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 7, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 0, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (76, 0x793f2cf27e5de8fb13c9f99793f34f47d8de4fcc3b1f3a793f14f27e2de8fb0bc9f89763e72c647c9d0f3cba1e7a743cf6e447c1d0f4dba1e9c743d3ae447a1c0f4fb81ea1703d3ce07a81bc8c9340e06681c10d63615a0703b40e096b1b0cd038299c6bfb60e036c1c08d63611b0702b38d7e681c16d03835ac6c1340e0c681c1cd6360da0707b38d7d5a0c76b418f5602d72d063c5a0c7cb016bd6831fac05b0640c6ec818e1582d1b20639560b48ac18b58c912b01598602a40be59b17490b2d065d5a0cbeb0175d6832f2d0660580bb0b41989602ed2b0631)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 0, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 7, 7, 7, 6, 4, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 7, 7, 6, 4, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 7, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 7, 7, 7, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0xfe190dfc3223e85b6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x4586308b0c5d1016d220317440630870cb10a367a082ff408632)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (17, 0x43865a970c8b0e194a44701488e01911c0128736639015499604870ca32237fe39011488dfc8e40131a2ae5f42d9be85b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xb522e36ae8e34d33ada916eb522db6ae8cf4d33a66a468d5295992d41b25a84e4b50ac96a1176d0271d22c63a454c748ab8e914f4d3286819f5c96a1992d44f25a8ae4b511c96a1b5c350b25a8764b50fc96a2192d45325a8b64b512bb68479c305e8c313d08a83c748bd8e91831d22fe6a46ac748b98e917728769e281fcc96a095c34bf25a82e4b507a114f18e915f1d22b6281f7c31759803e12f84b45e9863aa30e97643aae48d94e11c2b71ac56e3582d48b85a916fb223cf60470ea8c33551865aa30d15461aaa8c34d51867aa30e55c3506a8c37d51873ad308b5461b2a8c38d51870aa30dd5461aea8c36d48091a70171481c0e8c314d08a849c23793c4706788e04e11bd9c237d3846fe6c3dccc00c6),
      (14, 0x30c5d86c9067d96121b24147693dc618baed920cdae85df4d334e9a66ad34cd16e359adc6b25a9172)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x6e8865dd10bfbe2d477c5a96e8874)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (79, 0x1d07aa7b8f3f7d8afdfb15fff62bfbec56e7d8adbfb15b5f622e3ec45b7d88b5f91cbbfa5743ec5807d8adefb1177f62b77ec45d7c8e6ff73e63cec2079d822f88b81e720c3c6b97bc459ff88b85f116cfce415f9c82af390539439abda966fd4de9f88b64e720bdda963bc45c3f39064ed4ad1da91dfb523df3904ded4b41da91afb523876a4abed4927e22cf7c45bf788b62e720adce41539c8295914ebb229d9e64e63c45adf39058b229e9ce411ec8a7ef698abe82397cea88fb4c5c771194e75425da6273adb69f5b6d4eb6d2fd6da63a09b2f3aa24b2323dca86338d0eff015e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2604
