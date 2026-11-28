module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0030

private def images : List Nat := [
  0x38c2232295cdcc2020958cf32015263869818061288e4cdb0718049406b6a206011d21ada812806448af8b192201c958cf1018047406b6a1f13b669011632020a11a6e4b080540469b92c2018e30a488aa4f3b629011630090a01a2d2bc0f1a62c01147930048386959a291ae6e01187000ed7a40458d311ae6e011870104a639338180f3b6290116301046649317aa2f1a66c011470246b8b80461c001a5ec0114712006848ad7a848012503b56e01048530f19b84a820049b8ec100c85122c9ba6f3b62901163008cc221f25c040229066c26e0008a119b04b8020190a2be2c00806820ad7a848838049b0ea64c80725633c4023388a4c5b201048331717c9c0341841a66a02846231317c802230c85c1f2019cc00a2a2a000121443b22e2014c1226f3c400618047a46b40a0e0126c3a802019102b5ea0088a339336c002011103b56e010465492f6c048012133b56e71a6c00a2a2a16d1a66f01a25010c264e295b804119d35a62c2280c944677a004341cc1a66a931c6012291ac04339931a62a33a6c00a2a2a004638c29222a64dc6012291adab1a66f01a259100c828677a1cc818049a46b9ac698b406794024288e8cda60184474d2b6c0403224a7c5845100c944677a004740c26a26a6100674c698a802530904cde62018a11a704b8041298e3a6708ac699b40679448828069b4af71a0c00a6a2a002311488bdb20246f8ac066944e820069acad031c6012291ad311be6b019a5008c4441ed5ce291be6b019a5100c4441ed5cc40410ce8adb3008864416d7c9f369e2a0090510088332717a880128ce8cda8200cc121f25c004619d31a62a61013509e881880130d05cde830808839736104603a086c9446c5e79a80241404530489bcf10090622a2f6ca2f69e6a0090593da78a80241404628469c12e300448496d7a0023208c8cd6e03da78a80241402020ce5c5840289011a6e4b00c238c29222a349cc00a2a2a180219d31a62a100ca440ad9b9c4032065c902610137197040850720069acad10088530f19b80e330028a8a803986012291ac50438049b0ea3081073133510061388a8c9a802050231f359844029106cdc610088548ef8b000219911a5ea,
  0x10467313192880508ce9a62c0000453069718041198a4be7001802438ab8b002019c82b60a9b991598a810002011483b62e12006740ad928ce009102ae6c01048828ef93102019d02b64a0008c7197040848011503b66e018046386b821c6011901ae48010c2531e98c802311487b670000c2511e98b000339841a62a010c2532299b804309517a66c008867416d9200433a4c1a62a018446392b9c004508ce9a62c008c4549ed8200a1008c49df062840239278c8041198a8be48010485323371804609513a66e300447416d92006139848aa48610127197040800219cc1a62a2300a938698180221a086be4a01186129f14cd8403a6a3c502031c0224e35c040222065ba4c20182339698c8806184a7c5333004e820ad92846041047aa6c00082530e98b8023118e4ae700104c520ef9c004129864ba70000034ac06696691ae2e011870090433a6b6c002410ce8adb3019c41226d5c102041c62ae6c3080a440ad9b80c24dc65c1021180c740ab920460324e2ae0899180545e71a444031523be08008c85122c9b8ce830029a8a8100c4449ed5c040311528bda80100a638698184021a125b5e8300447412b6c80a248466c12e611c054e271a5c0208d06ad3311810428af9b0c20220e2ae6c91180545e71a444031483be7030082839ab4cc402190a6be32300448216d7c800310487b57001180545e71a4002184a6bd310080a418ad8b802021c62ae2c3080874cab8b0023208c7c573000443392b6c040311d36ad313004474d2b6c046039122b62a63a46012291ad8e998048a46b510109306971a0402a4c1a5c68bced9a40458d2b1b670011c76100a938698180402a0c1a5c660082545e74cc4603a082b64a3100c7406b9204402a083b66e74186012691ac44029103b66e0088e321b28a8ce00a132ad2c20193509e881880731428a246301d0129b349002230d05cde801048928ef8b004121523be2c0115011a6e4b040231487ca068a4ef9ac0468c0b1a62d019e5008ce22a326a0c01220e5cd84011c612a714b0024408c7cd661008a441b37180c201c958cf101006644697a848928068b4af33a4c00a2a2a048011523bdb0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1200 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1201 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x444a1885d340f2d281c780c181d4021c020d29601772f43327405dcbe0a875c13be242195003f2a2060fa40840ac14291821481039122042f6807783003312)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1202 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x495a5092b4a9256962313ba452634855ce102a011f39803e72f87a8450f4be617ad3422252074a1b8e949d1c8a7a375b9462b530a4afe18ad92352cb8646698c56ca17ad3a2c2cc44f94d89f29c13e54027ca684f94f89f2a215a9ae08284c1075b8a454f03918c27ca744f94f093264)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1203 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1204 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1205 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1206 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1207 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xa83e1948a8b280faa4e27409a5fb12c9cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1208 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0xa83de1507bb331f66541efca83de999b7c2a0f7c65add4a03e898a937280fa4501f30c30369407ce2f2d74501f5cb8a6b9407cd2d62f457ca64b21d295f29e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1209 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1210 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1b6476356080590e8caf94e1a6d0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1211 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x11459d228b31492d3a8a2cf91459c242cc74516608a2cb8f2b64a28b454516808faebd145a4a28b4446543a8a2cfd111f721d6964234766e0b5d04b3b1b82da3b40d8817434dc16a1fd68e3705c86e0b9cf92e91b82e128074e628198a01d41403a13d01d6628194b21d09403a32f2d94500eb8f2b531403a22be5346e0b6cc50321b82df3b40d66e0bb0dc1781d537439b8d4500eb0e2a4b1b82e9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1212 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1213 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1214 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x32cabd65980ec82b358e874b120641a85b6c38dd5817502f82775e3c88a6ca497591aaeb3345ce868b7c791681d62c9cbc583572aebc1958cba1643a9552954a96ad94d950a9726451968aa30bb0cc170198b2f50e1689e1f0d3c3eaa771c34d854a98c7412c4e7a50bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1215 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x198fb4762d18ea0441d04a2b9dd36722cec350b5d80b3a35329171e49ee1c479bb032b443a15a0742df03adbb0333443a768875cd10e89a21d19796a6688750a6ca68f2b6528cb3a5185c8660b84cc59836b0b34f0f78d981b53c3e635de446bbc8ed4ca49a21d23443a56938ccd10ea59f9bfb37095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1216 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1217 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x82a544f5900e04b4b3d63ee5a075cb272f5f9274402f897fb804590ea1e6a582c9cbe53654457ca81683ebbedb857e4a68fb6e1df31f33dda317ac7daf352a9e0e1fbbf31b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1218 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x6595fd28700964e604aea53659886f3a89650e00ac9cbf93397b2493a196669b2ca8691b2e9214212425f0348bf279d43ec8277600a5747c9dd4a133f1d270204b3a46894240ba666abcd0feb47c096958c549cc48199681d3c5afb8315ebb127005fee009860662c874ea6ca7e29a3f15f29f62526eb41f46211bac0aea0892055125202211e143e9c286911f0a2f5e119a2c1b472)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1219 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1220 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1221 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x9bd49735284e66e404c098d0a87492f5b381f94ecb0b07)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1222 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x26f52751d6959bd4a133780e8eb4a4cda9f9f2dad455a6a8608acec564a082213b0b867b2e94ec2e79d85c8150e8a7cb6683f29b9d85c13d975e76172ce70f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1223 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xa913758709df0e13c614096c1b97d33a80706e604ceb9cc0356d806aea7cb5b4f96b7bfa86f3b3ed2767d94ecfb79d9f733b3ee2765985f16c99d965d3db31e7659c4ecb3e9d9675455a7676598cf96ca1499a6e45a746a5988c8afe9f2d4d3e5b24585973532a26a653ed4ca81a994d35329c6a6536cfc93d9f928ce71b39f2d757a463ef42e54ecfb35a0f76322af676597de2b889d965b788f1276599cecb3c6a654377c8d6ef91b5d4379b9a31f706e16df29a5b2a55b5d75d68437e6a8154d502b9a9d6f6770fec8e2bd91084b221144e71aaa253c58abaf1a9680322a1ac2e3357eb8816165b5ccc6eb79a2d6731271e6ff56d092a98ced2ca8ba91d9951142e58152cb02bea7e3a14c0352964e8524543),
      (16, 0xb419a78372f6df2745b2a53c5544b68310e6ae00cd5c02c1b97f897302d057f548a78c1b979496ae6d9528d25a48)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1224 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1225 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x3264eeb01696602d2ac05a532a95150c942a19287432516864a350c941c9959b91267f1cd18e3088fc61122ec5b96864a46308c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1226 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1227 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1228 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1229 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1a352134229167f30ece8a059a2f8b325e9e5b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1230 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x6cdb843336ee666de3625f0b9dd37d7b8f9ac759b5797fb0d488d417a9a6715f4ae405df337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1231 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0x1bd6aeb7ad5b0f4be4dda94bb814f04f9508a45370e35361c6a7c34a556ddc3fda66360851f414293010be3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1232 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x38061eefcc3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1233 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1234 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1235 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x4516788a2ccfa71e2228b2f45165bd3ae21145a3228b41e8b48bcf2bcd111f6f31a314234746e0b60ed03a205d0c3705a67681ccdc1729f25d73705c0500ea4a01d2f2dc6628074914cdfcdc16e721c603705da754dbf8c4ef9b82e836c8ebc2b43b89a1270ad0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1236 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x2a0f84541f03b6d041507c132d6d4501f4ca03e8760a19280f9e5ac5efaf97e7532fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1237 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x3d64dd7a1a4895d4a3e86ae64ce5e7aca78f59329e8691e425ef7809c0f3933fe02657cb782205d323fdd4918a943bfa3978f3458847bfc8717624a3e428bdd8368e1dd6a7bbad1df82f06efe624fb6e19f31f0f75a3a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1238 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0xec5a35cee9ab443acfd38d4dac2d3f0e2f7df094fa1341e029ebe598a2eb333f8e37defbad7d98dfb6b0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1239 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0030
