module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0279

private def images : List Nat := [
  0x104a341e86ce3320189129e701251509ed418029c5843a56e4cc806444a79e3220189339638cc8053c4869c0493d426c106102716a8ef2a00293d443c52c9b00412a0643d2e2019312a278cc04129c64366c20151121e79b8043414243671010ce5090d5c0807244c99dd02018912a67010c274d106ad1250991011c7009c6612135a404730c29c10a101e869a255ca4f509910112701213309af42a510104a7190d712698016d30a6d819cb011230360672c0448c04645427c90601a13111e853002448c45c1cc01193119ea4400474cc26c10a2018e50a32418041194c921f184dc662c0448e707198b011230094821a4c742507198b01123008ce2224c54002440869298e9300412a0643c405123249ded00a4681169730045304e920d00098a21a697400c0104a8190f0088a33a2964e2850993011c700a067124962806740829b148921426440471c0850991011c7024806444a79d4c010528190f9b8806244a89e4c20151121e7009c48192b934809a62c19dea64c0412a0643c0430a0e4366b010c27450d9ac02712066264b644809244a79d9320229129e75448093c4869c0264c864add09c480624ce58c045484c820ce101b3519e544002548868a58e9448053c4869d51010527190d011429450d79e0b010d26090f82c807244c99c0450a4c43e2774c806244a89d1150993011c764c805444879c02611c65ce08202299b06b71840922062adcc010c2731109ad849a5c05c0c2624809444a79dc92019312a27010d0131e85499120269339630104a339a884c0450a4f441a774c04341424340284cc44b98a00a4f410f1530402418a3ba488a4809bc4a69c8c945407a0469a4806444a79d845480e408d0232697017030840239483b2508a48093c4a69e6c201c9341633004a838a89324c2022933963008d02292e64a2c2026933963010465320893c02838ca64905202516096e32040848c45b98974004349424360e010d25090d2315203902340061208e92991231d302a06120405110664a0f0104a3320874c02338888b1520091221a2a6380450991449e72004a33a488344801213619cb638809a44a89c04119527220d0088a3424c7240020189129e7,
  0x2024c8a54f38cce1020b2224d010c26450e9ac482014f332512014293d1069dc061269544e3981848a54f38c4081a6d7256530102935517962c0104a7191253004149c64426c010ce50910101449353179c4071a0864d655088093ccc8a404128ce9220d1014443d9289d910104a71912045b3509e541889945805b8c264c043394244004838c26490a2026e8a4cd58d422019133a6964804129c644006509b3415f12024a8304879d8e0104a819127188064c4a8a480932293396300a067111262dcc010d0509121ae0693408796601194d820af00a067124b4b22f4484a3008c01a4f408b1530027198484d2a100d26bd2b2c52b201d31322700951610f34b9cc2026934163011d3129a6440061208e8a99301192119ea4400c201c9341638b0809244a79e6c20229129e7100d0536482bc046484a71910008ce22a6c4c5f240951011879288083c4869e504094f0118701046549a87c40411952821af64880724d058c4a0111271a0d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11160 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11161 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x2743384ee6f09d0eb13b9c81e8fc44ab7688d7390f4808201c583d2ad8723ef0e47e01a6e2432d62849a180bbae0144aa825782840b010799a40d789014f13824bf403bc040526f0065a60070c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11162 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0xedf8c2059903363987ec7c0f1ba21e373c33639476fbd0e19431bbb10344aac34d9f0cd8de0d361e1775ac2eeb78c2cfe172dc82ca56054a260a2963)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11163 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x5d5b1cacb5796d7352c0e28565ed4acbd4069b3d2abb04536e9ca3278869b0e27d6c04ca880954dd119a752347524677408cd3891a3a024b200467724885b690ccc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11164 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11165 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x22e865425008889bc10f6a72127f9414cde279ab102afa18265829b7f24a6278a6dfc1298700bd3164a627c99510932a582530e44a5f88fed098497793eb482125d08f60d997c5873d83645f160876e670f1b351dbafa79a45cdb4d11daa383a2e76725b7ce23881bc1843783066f0614a2f7e19680b28bdf66da67ccb4129ad7e2345cbc67b97cc6f0e996aba31bbd45f0dbcc132e97c36d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11166 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0xabb3a957675aaece6545dbc91b3d92367929965e345cf0a49d712367d05e988093250a39f682576828745b4fdd84126401392c10f1b384d2bea9695c92d2b5a5a56c4b4ade1264a9310fe25a56e4a677e93cd352367c23ddf748d9e88f77d878d6d2342cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11167 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11168 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0xb6ba2312a251bd4aac3715d815008dea535f575cbda894885b72eab265ca3eeb76175729022dd85b2aafacb16170aabeaad585e59a892b161695c53b2b4a89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11169 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x889ba1a4b2fae66e86840a0125df1a102884974436b0becfac98e2374b3585b55d18ac9a31993462b2e82009324a9887b99346231f417)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11170 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11171 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xebb521d2f7cb9ea3973d4708f77a53932db9436b47bbf09696051a16638a3b3703420e06839bf73c119a7c23476c8f77540ef0281de006ecab6da73912d18e2342f86c464ad65b09aab622342f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11172 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x21ed9143db21079fe50f6c7c157a8304ca6468f148d1df36a6ac2654b8fea096056731f5a1d31c74101a7d49952dbfaaba1dba963b7528db4ef9daa397eb446fd6838de0c41bc18023351a3b74848cd46119de97d30b6cda749f348cbdde187bb92cf4a739e619fbc173a772dc0ed1c44d6c3919ee5e31bb926ba6e892ba1119dea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11173 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 6 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (59, 0xebb51e6583aa726444e4c9b315b655766e2aecdd4e4b069695fa5d430a5a57d71476b2cc161c51d94af0067147569c91616ac1d2d583b5ab078b560e2503adb557ec5ab072e99484616c80c2d4e47c77ce515f1d32b13a64ee185b1f27597876fc9c96e7919b1d03b7df466c738edf7c91cfb628a57461680482d038fce531d8782353bec6345b8bb4228f8f662ad1ba3e3b689add3115ce21c37643056185826108136216097c204d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11174 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11175 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11176 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x28d394cf6d03a253eb43a56282b724fdf0e9eda093b6a5e68d1ecd1aa19c2e71365ba668f02cd1e02)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11177 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 2, 0, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0xa8d2cb3db3e276efbcf6cfa9ed9ed4e5b7e691f8535739a5347b4a68e6691f8d256ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11178 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x586a5eb0d4b961a962c50f0586a5bb2a899628772c352ed7e965afd2c34d5be6b8d12d71a1dad5d853468e668d4ed646ec9a3c0156bc26a8f12548b4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11179 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x2c34dacf6cf7b0d3693db3e6d32afd869afb3bc214e5b7a9ab9f571a369a47d34d5ccdacb573556c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11180 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11181 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x586a21b0d4415c6906d77685aef05)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11182 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11183 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 6, 2, 0, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x2e73bed46963b9cee74a68ddb4875d29a3eb80a576e26f294d1fdb0bf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11184 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 2, 0, 2, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11185 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11186 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11187 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11188 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11189 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11190 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11191 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11192 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11193 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11194 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11195 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11196 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 6, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11197 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 4, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11198 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 4, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11199 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 4, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0279
