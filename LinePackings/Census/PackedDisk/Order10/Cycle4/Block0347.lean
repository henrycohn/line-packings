module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0347

private def images : List Nat := [
  0x100ca441e56cd84049c61ae0800086731634c4061388a4c64d30810730a99a844029103b66e2300a938e34c080628467ce09008868216d7c880638c25c9110118612a4f8a58403a6a19e28031c0226271ac40321447c59310088819ab74880608ce9ad312018612a4f8a4c013a08595b211810411af54c002094c79d31008c463a295cc041314889df30104a61a2974c0000d2b200cd9bced8a44022e691ae2e3008c0090433a335b402410ce9456d019c4122336adf13b6691008b40810719a55ccc202910795b3030937186b82046031d0495721180c939255c2646015143ce31100c549277c002321447c59333a0c00933514023208c7c66b93ced8a44022c091ae2e3008c100c444a2f6ac40311524c5ed03ced8a44022c040298e38d30100868492b6bcc0111d09a56d02892119ed8258470153444e3700823424d5a4460410a695f330808839a55ce446015143ce31100c522277cc403111093dab3008283a4d5a4045304884de70090622a717b4402190a9b5f1300448226b6bc04628467ce09000c41222f6ac046015143ce30008612a0d7a40242806745a50080a419e56c402021c6695713080874da55c4023208c93e2b0004433a295b440311d3835693004474e295b44603912595b163a460115148d8e998045452351010930e34ba0402a4c38d2e8bced9a44022d2b1b6703008e6100a938e34c00402a0c38d2e600825464f3a44603a08595b23100c741235c84402a0879db3141c801993595d06180454d23039860115148c440291079db30088e3216d944ce00a136956964c807260b19c8064d423bd10201cc508f14484801a12595af301d0128ad9a402230d04ae6f01046649698bc4a01912695f112004941e76ac480115289ded01048929a77c4480121379dab01048549a77c404540466cdc90118e3097244584019d358d3164dc60115148c40231483be508bce99b08012a2b1a66d200cf038c2232514ac488280674da513a080199359406730024c54502c698b48033c0c718045452312a08011b371c48838045cd8733a4c00931514023388a4c64d30048838ab9b0047184a6ce2900910230ef9ac40229103b66e030807260b19c040199158d2f,
  0x11c664d634c4485400674da51391001993595af89e6a2004800948238f19b40c33804545238288093d233b62b48e6d200cf121d30117161c0a2020f48ced02d238b48033d84301d358d319b880626271ac043404a6be6903880626271acce64c024c5450104a341ed9a60e010d2435631200654991794006388a19e2864cce0115148c80530467ce096c9e78a88012080540466cdc97199300931515d0010d2435630114263a274ce4c33804545239b5e78a8801224d79e2a20048035e78a88012000228466c5c9018482324f8ac043384a9362912152019d16940c228467ce0974080626671ac480121272da7010465324f8a406230488be4b001cc30965445cc3400454d231010a819e56cc0a120046c5c701142645e74cc80128ce836691200484dcb69d8e2026989c6b0104654a0d7a402228ce8a66d001237ac80334801219272e272004654a0d7a404508cc9c52f00904619f15cc488008a9bced819c01226d2ac40311488bdb3100c4629317c802400cd8acaf100c4441ed5cc40311524bdb0100867412b6c8c01118e8a5736008233a6b4c400208cc8ad2f019c01222d2ac00111867a571100c443a6d5c4024008a8bced50900232713bd402090f9b4f18090022a6f3b4002090a8b4ef8bc699b0c022804119cc5a63220142339b34c4000114c38d2e0104662a297cc060090e695710008a119ed82402019c8595b06c24f2a06b300020114879db1000ed7a44022c48019d0595b233802441a55cc041220a69df240806741656c800231c61ae0812004541e76cc060118e48d7020152638e34c0061288e8a66d71804641235c8043094c9bd314c46f9ac80334041298e89d33008c45222f6cc091be2b200cd000c2511af4c4003398458d31010c2531f14cc8a0325148cef010c2545af4cc02219d04adb2010d0731634cc0433a4c58d31010ce64d634c66b1a62d200cf6ac699bc80344061118e8a5738a46f9ac8033404508ce6cd310090a238f19b402311524bdb05100c945233bc04740c25b51302840232293bd8a1008e9a4f101046629317c8041214c3c66e01182545e74cc80130d04ae6f300447412b6c806139844c55203da78a88012180219d358d31,
  0x48e2b9b8c0230ce0099354525010c274dab4c48062a4e38d30120c08366b2bc04309cc9ad3110208719a55ccce1020b934a9010c26466b4bd500104874da71208053e713b48082a4c38d2e0110282a6d3bc482014f944ed0110253e6d3c4c0409d36957178e299b0c022a005124c38d2e48e6b8b8c0231805124e38d3000144830e34b9923380454523101c6821656c8c0611d048d7202804121d169de7936291008b0104a33a0d9a4405111079db35088093e293b52393e2b200cd54048011b371e0a0104874da7730043411258c04119526be297b6279a8801226b48e2d200cf010486497179d502024f48ced01206731634ce4a120046c5c7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13880 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (52, 0x104afe121c02119cc012ea53104c430e6a25121c01119cbf111cbd10a4e8104cd3104a860fd9740f50840f4be00e8bf20e6a1f0d89dd0d14ae0cc9dd0c099f0bc9c00396740b09420add330a2f3409d68f039695092a4e04a0660403a708efb8082f5d031c0107dc0107606606c3a706329f05b47e05729f04a9370407d102a37503aea003102a03148002a3c20269c201c88f010bd700b345003472)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13881 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13882 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13883 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x16ea4b164a1315dc8015098d14c3a41456ce13f29d130b07)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13884 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x16ea4e1ad69516ea5015de031ad69415da9f1896d61a569a19c11517c56419411017c2e11865d217c2e717c2e414c3a21896cd13f29b17c2e01865d717c2e51770f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13885 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (96, 0x1d89ba2f42772f42782ec0962e5cbe15ea012e5cc015eb9c2d9ab62d9aba1896b61896b72d543717cfb417cfb217cfb717cfb917cfb817cb302c96c917cb2e186cc717cb3817cb3e17cb3a1a569d17cb311896ca2c4cd32b969d234b31228afe1896a61896c9210b2e29b2a229b29f29b2a029b29a29b29c29b29b2b724f2b72511771b31896ba2a918f2a85ca17cfb30407bb228abd17cb2f2a2b8817cb2d2a23c417cb3317cb3c29b2a129723529723628c37928518f279b8527653426aa55266bae2590df16502a16502b164eb7255c3f249c5724908424908a241c6a1d4a7823abaf234b40228a86225c6621eb88210b2d20b31b2073451ff3121f737f1eb4241e319d1bca8b1d8ecc1d450b1302a51302be1cf1d01c00d41bc9d01b4543),
      (16, 0x258cd32e5cbd2764e826aa53302a25258c43165c01165c022e5cbf2fdcc0258afe1d8a782e5cbc1b5ab926aa511b5a48)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13886 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13887 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x32c9dd3396963396953396943352a219c94219c94319c94519c94619c94132cacd32499f319a3130888f3088913116e519c9483088c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13888 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13889 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13890 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13891 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x37548436c52236730e35c502350be234cbd334308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13892 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (13, 0x3cdb843c1b773c1b783bcbe13b5d373adc7c3a1d6639f2ff395488388bd4381c5737dc80297337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13893 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (15, 0x42daba42dab6424be441d4a541053c40f2a12c4537401a9b401a9f3f94aa3f5c3f3eb31b3e147d3d85263d0be3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13894 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x438c3d434c3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13895 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13896 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13897 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (36, 0x4c0b3c4c0b334ce3c44c0b2f4c0b2d4ceb884c0b464c0b414bda454b4af34aa3ed4a1a31499a3a4582d84920740add0c4582d34920734582e548a5d74582e04783a94783a5485c664783a405b37f4582dc471c604582ed46d36f4609df4582e8456475442d0e44b424442d0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13898 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x4f87c24f87c0505a084f87c14f6b6a4787d34787d04e8a194787cf4e317b4df2fc4d32fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13899 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (30, 0x5549ba549a4812ea51549ab9111cbc554a78554994549a470f4bde5289c054499f52899553ef040add3209eea4092a5052747253734502a3df471c5d03147c010bdd00347050da9e50da3b52af0652731251db865163e150da3a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13900 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (15, 0x31168d3b5d355ac3ac5a1c6a55b0b4599c5e5970945889a0528a7a58331457b3335771be56aeb55631bf55b0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13901 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13902 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (25, 0x5c4bd75b888f5c4bdd5c4bda5b88915c4be35c936c1896d719c11617c56517c2f05c937417c2ec1896ce5d319d17c2ed5c936f1770f65c4bd0164a145c4bd35b889018aea75b719a130af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13903 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (48, 0x604bf25f8be0302a1f6399745f9084258a861d89945f8bde1b5a472f427b2ec0975f8be65f908a5f8be41896b863103317cfc217cfbe17cfbf17cb4941ea1d17cb4417cb4562abaf17cb4062726429b29e29b29d2b72501771b461829d17cb46611a4517cb4129723860c2ad604a6f5f8bdc266bad16502d164eb85f8be22490865f31bf5eb2fd5e719a5d80a61302af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13904 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x65098d19c94419c94764c88e3088906408c66408c76408c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13905 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13906 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13907 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13908 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13909 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13910 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13911 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13912 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (36, 0x750fba74d66c74011273968773248e72e39b72567871d66871566a70f28a7030f3685d356fef04685d326f5a9e6ee0746e02d8685d0c6de4756d4c3c685d376cd4a56c1a9b6bf2ff6b56b86a936c6a325069dac0691ac868cbed685d6567c9c8674af866b09c660bf665c9d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13913 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (86, 0x76943782d6b782d6b683503382d6b88109418109468109438109458109428212a281888e81094781094480a4038012a27f9a9e71567b71567f7f529a71567e71567d71567c7ec39e78169a7e56d671d6747156766e02d770f2916a324f71d67771d67971d6787e56d77dd36c7d728a7c129a7c893f7c89487b31b37ab2517ab24f7c129b7b87b3030a1201c8c77b31b47ab25078167d78167e7724807a303379db666de48075d67d75d67e772476685d366c2f34685d337964036ee06c6e02da685d0d6de4766d4c34685d3876949d685d3478f3286b56b76b56d66a3251685d67782ea2685d6477a39b6de48e77247568cbd4685d667694886c1c7c7632ff75d66c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13914 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13915 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13916 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x839d36844945839d35839d38844946839d37839d678507b384929b839d66844947839d65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13917 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (56, 0x78168f839d33886f34895674844942782ea4839d328c2f04895668839d34844943885a9b87167c87167e87167d87167f87167b84929a8bc39e8b410c78168e8a42d4839d0d8ae06c8a42da75d6768a42d787168f87168e6e02d487f1b38716868716878ae0738a42d3839d0c8ae0748a42d875d66a89f0f3781686839d64872ea289567989567788ca12885c7c844944872ea46ee0736e02d387f1b4872ea3869ac0860af885af13)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13918 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13919 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x90053d91d49d91d43787169a8f494893d29a8f493f93453c9294a5924fba90053c91d4889110336b56d79088c79005428f89c89005438f89d08e8c348f49418e8c3c8e41128d0bd48dc88e8d0bed8ccbf6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0347
