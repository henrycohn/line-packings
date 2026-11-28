module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0424

private def images : List Nat := [
  0x7b4d21011022a90449aea88ab3004e01904a31509c0c20490e22a8d7300430a8a4426869a02049c45500e340482564a64166708126111402cce1020c222424008e3414ca4c4a01106931d0a89003289073255140065110e65242700c82418a9560eab51231542001c460946a491001840821c4549a0600861394884c0d340404388a942a24100a71992540482024e3328a9090403206751ea01102930d0abd402205561a137d44820150332488a85464c0471ea0119aa7c9058d2424100a71991849c6ab16022475838d362c0448e5040a8a7808c3d1cc980868a84875593010d150902442a032a6e23004548c273510a52240494f121a764c80a2a2243cf47890402a0664d4f12080a40cc9aa224100c919d5548482028e3322021854731109ac40922153156e62a802205271a0d63a93010d15090e832a021a6a120404365431570711928aa807a04601a151208f9298024aa2519b043aae01206928486880e8a8883b29274194010d35090e9b28021a2a12208ab5d31156600906051d02326ba3c044094c3424a780881558684c482024a819947a9e24101281994134c09410475166708124408aa354f01102930d0ac9e24100a819947c848201503328d118138548e4aeb012080538cc955c68100c409539280440a0c33ab0118137548c4add5340806204a9ba069100c40955009c6650909a5468480c2384aaa5c021ab09890d5b080946a953ce37100c9d12a89c6e3400c2544a9a60240144a99927ba93600868a8485008282246755b154d8020aae3200c256698ac67788c074e8b6452504ea9744833b1530104e355106ada680102911547c08063a8954ce3100869410eab54aa458020a6e32006740482564a6080434a087556d1008644950ab5e02398251a92442047315404d02308c084aaf4ada59912c7500b8185574d8021a2a1200c2269190cef54006209526510f819c040aa4549a472670a816d30a6670102a91506924caaa007a0468090071aa464d75338081408a936067010291154698022518e546698090051246651e230212aa1cb69446042b36b92b288c084aad725650184da4dc55c522301d0a35335948c4cdd402e0611a001490d551e5042a974c833b14011a0e992ab4b0934b1d402e06112299b2805b8c20284674092ab12c011d54cd633c40c238d0156485500464d3158cef04dc4128cca22060090f936912ad519b004155c640046732849c52a,
  0x28a93d10115a600086151cc42e71338026128854a268004c2390aa4c04309d0621759c1d26a2862a840a44043098a43a74999c0132082280440a50519b47b22021854521d342a4f85445698069804c2390aa4593010c272910ac0154ba6419d8a13c8042a466522492a2ca012e309a23028e99131592547b2204acc2808065124c4bead11810754899ae4d120c08288ead1802184e5221344a0d7544559808855ae988ab302ab338408308893a756a2062a840102069350b2be8e60086141489564d340404388aa3ab06a2462a8409204a3020c23ab01180e654899adc23028c991315baa68004c9208aab8d00099241153a99c013208229c610208a91526880a2522861df2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x6df64430d8160384b501c268859bb280709740384c10a3fc084d5d0822a9f00e578206465582e09f4110a040671c201c267811ea0807097e00232e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 4, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (66, 0x46d6903f573b2ec26216a14d0b230c0356d1a1ab68d949b080a4dbe84d83b928c6720d997a06b0ba42a635d15335a1360ea0a319ce5669282b349395100c0a4d8184d840d0db22586d9128a4d80c526de326c1e4146338c54c70a4f819626c2098d97a5c96ca2647886c0dc17292d7a1054c0cc49411723c45c9121d5884f7a23c5abd20c5290fd5b9c78b5763a816b17943b0c963d870c4483665e91abf990c9666060fb0a2a63601795520b16a2854cd6e29425113475e09602c042a5de23511b10a97887521203c90101d4849)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 2, 0, 4, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 4, 2, 0, 3, 1, 0, 1] 9 383 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x6981d134c0ed1a607709b08306982e234c19f1a60d00d3034a6981a734c0d41b58eaccac0446a5d4a34b22399de44ccac0706964b134b25619de5d8d2c95a67797732b01b188a168c0b4365f2818)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 3, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x2118acd005f64832f21419798a00bf74fc5fb67d4af93d14369e580a8ee5032752e3439af6f1cd7b74e2cf6e6e2450)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 2, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x490b6b220bb452ccb709121ea419794a0cbd99065f34882ed24a2cd9a00bec5065e4e832f984912ec220bb4108c56291294f419791a0cbd85065f268f2ee8469764a20bb89005f02832f334513c620cbdb5065f3e832ee7441774a1d3415065f0e832f84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x2b8a18d5c510273603b562ac22a88b0d529780a94baa532ca7a99653948e37673603a522d89a9969254cb490a4728b5127a2a697cb534be78a05d3b4fad3fa7163c134be769849c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x1645eb6b22f79523346b016891686084b04f0b58278dac8bde97cb5b2b4305e582794ac8bd65645eeca4668b602d11ad0c101609e12b04f195f2cbd2919a397cb5b4b71c775e25632e959a1721b64b90db15b8a642c8be2d6e2968b714be5a1807ac8bf2548cd14b04f33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0xcc7bc35a182fadc71e596af7279602b64147c1c59ed98eaed8c5569762ab4c1b88fecf2c052c219f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 2, 0, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x1b050e2735edc6b142f9cd7b7da89728d12ece69978bb44bb799c5dbc7e2f18)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 2, 0, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 0, 3, 1, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 5, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 2, 0, 3, 1, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x89364042c7f0a3c4b071e259a8f12cdc709556384a8f1e25848e12a9c7896723c4b3b1c2554780ed73c076b5e0326d1a1ac34a2cd8a5166c128b35f1981458cc0a3466051e044be1144e9d8ba47cc49df8a2302a514462b893bf0c46054e24de2711815487bf6a42c7ef21a41b10b1fbd848e46c1c768e0a36ff051b804a2ccf40897ce0037c3003b4f802dae3f9ecb1244d1af64b23780dbf24896f1244b809225bd7e1322a4896f9244b7e9225bb7d076f3905529c702f4e6606e7332d338e04fdc702fce3817b71c0be38e05f5f04de2f64b257b2590bd1c405e8e2aef63e097a380bbcdc76de03b64f01dc1780ed8bb80475dc02beee01607686a0bad69692ccb6ae640f84b32da38e06d1d0b114e660a2720864b8e06d5c702cae065216f01293701329b8083eda06b1),
      (8, 0x8d0d63251641528b2089459038112f64812c7e469869203e06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x4ad203a5a1c5f2b480a92a428ca423ca4c3ec3254876)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x490b692485b41242da34532779c141c4d9a4ad242d9ef01dd69e8d66d150cd69047294729f5a2993ecc8be8a645f4d323fcca1123e529a38a830435127651a2993ace0a0e66c9264f01ddd9e8d68cf46b4a8a866945327b9925d74c8bea6647f9f1277eba0c135a489749244ba09225d1a2996b4e0a14de8e1f4f01dd0780ee8cf46b328a876548391ca39523514cb7a645f71322fbf991ffcd08f0828302d14181c0893b274f46b5a7c50873828699c1436468611a7a35913d1ace9e8d65a2832b6469751322fd79917eccc900b676704d3b19dd9c14253c06e0e6a59ad3828479b3494bc077826a7477352cd99917d621d4fd260f5292e1678)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0424
