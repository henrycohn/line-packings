module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0596

private def images : List Nat := [
  0x7096604ea82322e32040ac18454a696522021dea119c012184ac1525cccea8811611028100663aab4cc4e200d464d698c04d921f401147aa593880877a842700cc512b34c4cc100904494fa8a80331449c52f98aae43600228f14b2930106b719809a891a890f3b8156113312a276ccd0a0809711464004a71254645c2ac10d9008a3ae66750408b08813004740d34aead32840acdc44c5a6508149b8898c8ca102916112f919420562c225e2700cc412925401132e6203d844441461133339639828c2262253ce2a008c71a295cdd332ea20458440a60339444c594350025308f8a670999b51012e229209b091a894f382246504a3be48150066208f92a009008a309b0439a2ac10f9008a38a4033104ac14e00a6e43600228ee4b2b3010f1509a281813a288e48a00339449a5946480451855821c67080442a2ca48cc1008e44950ad41361131129e7128c0239914cea251804a31e98ce209288fa890d3b0c400a8a8224f6990204a8e22a2241804a320a93ccc1009454d31789460126ea3229809a604eaa23932a8951301e92300261151a224f3ce26650407a888898801514e449a0320408498453c0620052539106b4c8102b271151044cc9080f5110e809123028a23050019ca2266ca4242450c07a88c809c604e8a2312ea89103024a2311333a820458453a66650408a888330402410f54aa680048611f25504a3009072594922a2548c08b08e138803215165242700cc41234548483008e64954889460120ea326984ccea080961150320409518453e151224603d4460202448c07a88c12004538d2a3226608048228a93cd00090c2564a78a003394495189419420564e2323032040ac98453db512a66045247368254cc08a48e8cccea804b6a0825180483a8c4cd0271813a288c8b8c81021261154650045184f9220d909143022a239b5122460454474666650025b9048bd52a80876a04c999d4009704119154ea021de8141f26d0483a880881c614ea443571130c0ac90453e22618149208a7cc4c302344114f7098604e8822a20130c08c90453dc2618149208a8804c302504114f944cca004b720936bab0120ea2018071853a11105ac4e3027541191589c604e882322e6c2b2120ea200483008e64152a09060124c72a156be15909075100ea19921022a22222598159a08c7ac0e30a742220d0096604668231e06ba70120ea2022061853a110e58246640407a888,
  0x194400a92821af599d4988116110b33ab31022c2222022a861364872cce9d4026c104a008a9184d821c2610069d60e5a4ca20054939106c4cca48407a888a89109180f5118672040ac184548ca200528390da898401a919ad2f89992a004b72082a30c09bd444c44a200d28d18978a8c302324114fa89109900b7198f0119540a6b340c4009146424a7d00464d028acce11006649548a5ee65533010f150a4243ea402e06608c023ab09a56d84dc8136a032cb58b9026cc0659444019d454d2c8aa8c20232119c95498404682339223008cac26972e42442a402dc662848954806c0ce71a159100d40952408047d18a89e840090f6424a3d480121ec8494750910a1013719900119540a6b33a334900fa184a6a804755029b4d0008ceaa8936a211a30804cc4672c0023268145667424a201f4119897c9440468233122200cc8229253c0233a8a24e08688c022a2e951890100243d90928f353291010ef40a2a955e021da8151528bc043b5027d5840466232d2a121f520270331402328814dc6831549c4043bd028d14403e46121af92880ac0c24340233aaa236089014c9c4043bd026514404646121e2200ce42a3464a925100f8184868880331c8a4950008cca289372213755668b0402266ea30cb800482ca0a202ae3090da2992880877a05054aaf120ec2024a855e021da811902011d062a55130c024688549e651002aca086bd881009091d5473c48954805c0cc9890fa900b8198682040ac98453cca20055939106cc48850805b8cc128803468e64d2f542b3010ed40a6a63a8021e281454c954043bd023388014950436b1a808a309b243a6b33a801360824e265d4407b088120803518e5ce34719921022a220ce408109308aa198400a4a72215a44cc9080f51100238c29d14883448200d2539948cdaea40483a88001102341ca652640560a7cc4869c8093151a890f3808f40a7561a0b944cca080f51112a808a309b043a551220603d4464680228c26c90e618801494e442ab999d4009b04123532e6203d8444a82544c07a48c4c593a80877a851a9992101ea222343324203d444480c30a34221cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1a86960e42c08721606390afe1c851f05c5fe42e2fb8360d3b1a869c8e42bfc4e20b0360d341a869985c6b006c1a74020aff0b8cd405c66a46a1c5a3214310b8cf705c67bc2e33d81919dd0b8cdf05c670c62308c2e0cad1706560b832ac2e3338230bf61185f808c2fbc4617e8230bf81185fb89c30f04e187a270c3913861d09c30ec5a11f82b08ff1484a189c311c4a0020230c0d118606084000c102d800816c5040b5f8303ad83e14ba15099d0b8c3685c61982e30ac17185c0b8c3705c60ac2e30081718300b8bf30742384341a5e1a0d2c0d069706834cc1034b6081a5a06075a054267c2e3694171b4c0b8d9a8646c342e35c4171ae80a84968082c08041606020afe09860f844235c1818180f0c2106060682c5a5410346c081a4003807f014001c04147c000003),
      (21, 0x4b569d25ab531255b086c1a82360d401b069f91c32b48e1958470cab22adf590d63348051763e3e861f1f300f529f4764a04360d371b069b0d834d46a1a5e350d2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x37135096cbcbcb656425e5e145241642889544b65e5ca15b154f9057a747dc5361a6e9b0d354d869b26c34d1327cce964a89380827a64f96d327cd2964a854b2546a64fa15327cbe964a794c9f3e264fa19327cc0964a7d3e95c818c31812a123a700c472f2d9d184edb0bcb6705e5b392e1151a49533d2270dc8f68f92740fe9308a34e0187a700c3c38061d1c030ece018728d546f45b290220250c9842cc80250643902da1007350603548025023f00081dd7238fa51547258ee3808519e90d48eeb9247930273bae481dd7244ea5012700bb13695c29d4a020e4b1de7010a5371d089b4ae28b65e546b3edf34c1c6930ac04b85a844c2b093309271904464c622325e5c9230a1a91797240bcb9225c30272d95849640b34ae249c542b8a299d08940fb7c9d071a4c2f2a),
      (26, 0x156d64a7d28c0392c681c0416910163cac669655b5969e4c0ccf25ab05e5e1355b5972a16f38f26064ab6b282f2e4aaa0f1c950b7d67d28bb392c669c04160dc4d3ca62803392c689c041751016406e260a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2740f3b6067b9c62862d819ec6c0cf7b79acb5c2cd2c775e136f3597170c0ccb85ab03e3e691f1f2d8f52a347a950a5326a12993051dd7851bb05904c2f2f261590b6061b5b4133ad8185c6c0c373606199b030acd81b4a6d04cfb606cd5b03698d456b1692b66b085cb9a8ad36d456b6692b643495b45a8ad46d456ad692b5eb5d23d5a8ad3ad456a6692b611f48604eeb66e7d21ce3bad9b3085cccf476d8775b3a3c91519dd6ce0eeb672ce546b682a39b3951bcc818c05901cd66060fb2803f976bee4bb5f73610b9a2b198a19107646981e75e347c31d69698eb4b2a15b166292de26c3505361a809b0d3f53100d1d48701842d78bf54cc3a90dfaed7cad842e70c0386e5faa6796c8a3578d1f26981fd5daf21aed791170ca40b6091d5a00d52c830856011aeae0007),
      (55, 0x12d5a8c96ad5a4956bd7d2d2d3e96965dcb62cf619dd6c0cdf360670c8ab79cde6b282e18190f8fa147c7cbe3d4a797c92a8bb96c54985e5cd8182b6c0c183606011ec361ad81ae26c0d743d123d5e44b78f018461f1f3e36824b5bcd64e3d4a99772d583605fe5b03580775c95761057b605f9942b5603e3e50751a77a6c34ed361a74453c72740fb8b9823852c9532993e506c0bee12d5ad896ad364956d124ab643960ec9c2cc508f68f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (74, 0x96ad624956cd832fb94197dcdb03350d819a92010c0c3c8069b03338de6b2521ac68100a3007c7cce3d4a892015c8440816c764a0c53269e21ac68c3ca00e1a2d810d16bf868b62c34696e1a34b50d1a40868d1b16c859a142d2a5e5b372f2d9b100873924a999065f2b7e10df8302fbc1817f00c0bf446aa35c2551ce0cbc87065e4482047e40823fcbcb91c4358ee20145516cac04f25a84542b8521ac77bf0a021fe2e5cff17340d071689c41684e209e27105d11875b08c3ad1fe2e66ff17380605fb89c428c4e214a290b1e1485904002975f84380ff16bc0605fb0302fc1f85012270bb1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 6, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 6, 7, 4, 2, 0, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x12a231a9b90343d8677266360a3b4b33998d834d0a276546ac7331b042d90b74c05ab4b642a53016b9970b52cb02fd65446d5291f6a93047f490a8224854132608f393055f490974cb64f57220b5a90846ec7c2a6628403b1d0c778990a1c6c4bce325c97192e4c8b047ac582b2228500b132774)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 7, 4, 2, 0, 2, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 4, 2, 0, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 6, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 6, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 6, 7, 4, 2, 0, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 6, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 4, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 7, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x5108bbe9a40cb4832f6a51379d20cb1a8c5c7944234fa18fb3500a95e8054753e0be29c0733cf028be742a13380e66)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (49, 0x17a0da4be0a555f052baf829597a0da1be0a56de83662e85c7d7014cbb80a5d5cce23ee6b075733877b80e43de036eaec4bf57625f9ba171ddd0b8eae0296d73389ab68fea5b47f4ee029896f20e5ac8f915b47e92b23e436d1fa3b58741da003aece90c964383cb18fedd8023c6be146d5d2501ac8f9e5687e3eb43f1d591f3bab097ad409ac6a04c475519a0a9063cd409acea04c534f0932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 0, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0xb9afbfdccfcff54b7e5a22aeed40bcee985e4b2c547b9f6102d1159ddccfe6718bee3733f27b9af21695050b0c1a25860d13cfb071688a60718beffa04c9ac6313b67d83870c1b21860d91ce1a10e6c9ac70c1b4f9926aecb1504658a7f326aa59914946cb14f7e54959b2292bd9354ddc62c1be3160eb22927b8f0c89c62c30e2c08db0c11e78808bfc304ae618259f0c12bb6d27abb693d55bcb8b2de5c5b6f2e31b3a57a5ccfd92c64f756327c8c207a060c33eb0219c17f0263)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 7, 7, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0xa418b7ed8811a9062dd483170b794f65d0b90768d025b22e67b99c45dcd60dee670e773581ed8a4765d85c1eec2e0d6d2152b690a8dbc8952de44ab67488bb99c40d8c857b0818615f0a35bb0b5cebc5ad35e2d67ad168b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 7, 7, 4, 2, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 7, 4, 2, 0, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x1bd26b8a41970ee4957f7c54a7bd26b5a418fa520cb83764c37a22c71d1164c688b1c3724abdb9255d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 7, 4, 2, 0, 2, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x28c5c97462e4ca210a1d0c8076884ee9432805e0856470423d67025e73c0c77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 7, 7, 4, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 7, 7, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 7, 7, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 7, 7, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 7, 7, 4, 2, 0, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 7, 7, 4, 2, 0, 2, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 7, 7, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x71c2adf98425bcb1f5ce58fc14f0287b902d5fc70ac5e28f94f1c2ae38a3e8fc20a92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 7, 7, 4, 2, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x7706a62884609e1207cf09061d3482cbc243f1dc1a9eed147ef786a26944d77dc1a9ced147a768818bb23615d627f4eb102af3c86b7ac406fd41b77e80553d108d67a63ef3d31f8ca18fc24f82e927c174fd00ac4e79410f402b079e50413e0bae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0596
