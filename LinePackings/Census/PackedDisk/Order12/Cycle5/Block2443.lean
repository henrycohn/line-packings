module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2443

private def images : List Nat := [
  0x91840a215671191bc048200cb9b9946c8d040817ab88aa4848200cd5c1d61d2ce5ce040190db88c092214611cb9b00471857a291005ab3341a91acafb00c2aba0a921a51ceae5a6e401a0d4b2923c6e0129e58aa923bee0121a5980c2bba0aa21a535617009056be4ab80469c10ca39651ca8c4c6c4019cb99802a30968214f62a923c6e0121e533a16009056d64a34112009457de8c12212019c55d6cc920d050815b388c658ce2004bac112940ce40815b308a54848200cdac1d6341d61008b4cd9481840ac9166114f7300481857a29124ba761aea0341a571802a309692151a300471857929100118e12a893cef185cce408159b08a940ce40817ab08ab4048718159288c908c0b41d451189638d02004bbc9148b2761a6a033965700c2ada0a921a5700c2bc24aa21a5159d4200cb4c59213a96019854c64a141d6019854ce8a14dd6019854c68a8aaf23bea0121a57ca8a3c6c2011898484871817a288c141123008d7d15692ad03bea0121a5bc24a3be820118992af03bea0121a584a8a3bec20118901802930948214f0300471855929100424a3be820118910104bc24ca29e702a503bea0121a5028c2611d792215120c06ca16511d55304871017a48d034596100897d15215510200cd5cdd633a162004b6c914626d3011c71aeb07a80492057a30d0aa80482057930ce15d123008d7c554159103008dabd5212254200cf6ae1792ab03bee0121a533a172004bab51212212200cda2dd712912200cfa3617baa703bea0121a5a32f21a620229e712154818179308e0308a71857a49100280482055930ce34dd6009056d60a355d62004b6c11264697011433be48145543008f4cd968aab23bee0121a58b2b61a660339653418e100899d95433996100898d1520488a61855b410e9280482054b30ce5484861017ac0ce5484861015b40ce5480482057a30ce64696011433be489280482057a30ce48d9585dc79a880341d6408159b08a48d96855c79a880548807d2c811991201968aa6675523558807d24c3091095d027d1503008ca48807d94811991a58807c94c30910202768a9867552395c0482054530cea80c26de045224f33a172004b6c91412212200cd5ddd5a21428d9923008e5504861017940ce6284871016a48d08a9027de8401a4db30804c68e30952b38804cd9030954928807de8811991a29027de4401a0da28807de4c30910bc9027d1503008c4b0808cece309544b8809d590309568b0804ceca119d59b0804d5ca11a177a8808de88119938a8809d988119d5ab804bc0d3628487d0808d94811993bd0804c58e30952b48807d14811991bd0807c94c30910,
  0xb4e8c1a6260114fb566c1a6260114f3490f009458de8c58eed856457a0c064cce2004bbc114201549da286bce348eeb756056c8c02015465a2893ce3ade6c1a6260114f55993011c71a6b0341d51008b4cd964504a818169b08e8be8a3cec20118912004ac0cab31d3aaece1a66601191552d1011871a66ebaeae1a66601191bce8c1a6260114f9d6cc1a6260114f0088a71992bd229b2a33011871a6aebae0e1a6a601193b55cc1a66601151addcc1a66601151a34408d9067115312217200cd5d5d3202d49aa286bce3202d462a2893ce3754048184cb291255a33011871a6ae202d48a9e8934e3bd4407c9066115133993100898d954b54028b0869214fadc028b0869214f121563008f8cd95102cf9228a89da585c04408caa31d395c04408ca8b1d5754d02004b6c9162018a9da28a3ce3201548d9e8934e38aad3011871a6ae82eee1a6a601193758d02004b6c914756cc1a6660115175eac1a6660115134002730979215464c0471857a2910932f41a6203396533802a309682152010c2b31d49220b85404408cf9299612080ac956719916380481857a291201102a2a5671a0d01102bca14619cb1380682097a3152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x2243f61327822243f513278b22440a132796213b022042201e2b251f127b0dbc0a1e2b241d894d1c0f2b1c0f6e1922f51b12ac1a878e1895aa1895951895d2193ad8132751189483145acf132884175acf13280d16a8c0152c2e1458d5134be2134b2b132a3f13288e0acc6409dc7409dc730864df077259126cc406195f05401b11bffd10c5da0fd3b40fd3ae0e12530dbbf50dbc090c89100b0f2c0b0f6f0acd9109dd660864ed07725a06198a05402a044d37044da3031a1f02c5c1011273008780)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x2592e62727352894c52726da2896652592e327272423948d2592e226271c23948b2592e724225c23948e23948c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x23967e3e92e63e92e53e92e42393a223939d23939c23967d2649562393e53d8c3d3c8715213b043b43fd3ac53b3ac53c3ac53a27270939a4fb3832eb3768a8264aab26494e26270836c533264aa42727272726c92393e726271d2626c42393e635f59e34d3313308b33280d23192023092562c19152f190e2ec6002dc73f2727022c14722c14702c14732c146f2c14712c146e24250c2425042393f12b1ca52a149d2627422393f02905bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x3f9ab13f9ab23f9ad93f9ad83f9ad2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x3f9abc27272323942826271b2394262396b424225b23942c2396e42394272396ea2396b5239347)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x2727322894b72726d82896272893c74312773092754245e32749c92ec601274aa827270441a8a9152af740e808274aaf27495227270f2727382726dd289408)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x239344239345)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 6, 3, 0, 6, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x2749432593172649402593142592f02592ed27494725931d2592f82592f42592f22592fb45be0b44598525968c3ac56225931826493f2593152592f12592ee2c146325931e2592f92b1ca025930925933a25940e25933b25930c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 3, 0, 6, 6, 4, 1] 9 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x463bc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 6, 3, 0, 6, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 6, 6, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 3, 0, 6, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 3, 0, 6, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 6, 6, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 6, 3, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 6, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 6, 6, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 6, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 6, 3, 0, 6, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6ce40f6b4a856b5041629aca61130f6a680e6994365b9c88682f685da06f670de22f148b2f148d2f147d2f14262f14282f1414629acc641afc5a287b5a287c5a28765a28755a26086664d06664d2652c66629ace641afd642d916367c86367c663674f63673d629acb61130e6060ef5a2e9d5a2e8c5f29325e388f5e33cb5da06e5b9ca73192045cb4a05b9c842f148e2f142c5a28865922395834a65834a557074a56068a550c01550c035406ec52220753a20b52225152225352220852220653a20f53a21052225052225252220553a20e52224f51a0df508a714f9ebf4e1ed34e1ed44f9ec04f9ebe4e1ed24d9ec24d9ec34d9ec14c1f424c1f414c1f434c1f404c1f3b4c1f3e4c1f3d4c1f3c4c1f3f4b80d14a00d54901764807f6478175),
      (78, 0x629aaf7916d07f6fa35bab89699fd1670de07e05fb629aad7916d15a2302629ab07916cf75e6a35a2ebf7d43017c20b77920da629aae7916ce5222545222557920d96f96a37916ad7b46526f96a27916ac75e7386f96a17916ab74a5136f93337916d37ae8666f93327916d278d2917323a87323a97323a777223c77223d6f967b641ab9764f4f6f9679641ab75a26026f967a641ab875e8466f9678641aba74a50f73239373239173239473239272941e2f141d719e7d719e7c70068d70068b70068c70068e2f1fc06f967c641abb6ec1ad5241b26d99016d99036d93dd629acd641afe642d926ce4ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x8a9ad18916dc5221e95221e88920dd8792f68916d64d9eef4d9eed881ebc879321831aff86158a4d9edc85861a8585d085861b8408ab831b2d4d9f02828f338187f08005cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 2, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb4ab6592be78b3c32ab3c32bb2a35ea794fcb197b2991a06aee9786993f4aacb8daacb78b0dba1af650aaee97b8daf7b5f295996cdd8ad55765f2956aca52babbd72abbd71aaa983aaa948a9be44a8936ea79721a694139cb874a29cf4a5b6e4a4c181a4c1809cb8959cb873a39b8ba29dfea29dfda1413aa02f889d32179d32139d321a9d31729d321e9d316f9d30939b97ae9d328a9fabde9d328c9ea40c9d2dbd9d2dbb9d2dbe9d2da59d2dbf951dc899269798b73398b73297b8d196ab0d9cb8c697b7969b98359a1ae69a1ae89a1aea9a1ad199269e98b6ab98b6aa97b8a396ae0f951cb0949e9a939eba949e97939eb7949e99939eb992b38a919058908b5b8fb6c68fb6ca8ec12f8daee38c9b9b8c9ba58c9b9c8b9df98b9df78b9df2),
      (30, 0xa794f9b197aeb197afb894f4b99379a79720b19835b8971bb198369919feb7f0c1b59768aacb79b0dba2af6504b6f2dc92b3f192be7996cc76ad557792be68aaa949a9be5a9919fcb3c29eb59767b3c304b3c305b3c2a3b3c2a4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2443
