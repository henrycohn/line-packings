module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1176

private def images : List Nat := [
  0x10216a98899b98a612d48a80f9204612004652477aad00118aa09d7920d01008ca28cfbc9102398ab0214408d230048a408bbc9cc011c6809979215400912b90d1a298e1008aa20cdbca0e000d0a888f9214c011948a80f92046100c892891bd18eb4d2c23aa201a0b100d0aa08fbc94c0008e9984dac10a232caa01d2408d010216aa0877c94c10212ba0877d14c0184ab1209ab1d2612d34b80bac0c2711954c00bbc8c2b11934b80bac0c2019d699051a314810154ba0c56ca0e01a0ea9053b3148000d0ab8834cd8a011934b80bac0c2800d2bb8834d58ab4e2a132a6011c950804759078b29295d02051ec22a27008d0b11499b99412806822c57ca8c00048928878d18e010ce9b051bd1481020671117a3152000c2411d1a299310208910d7a298e000ce99051a31482018aa09d7920d0010d0b098f92154010489198bac1d6201969b84bac0c80088eb194dac1120088ca28cfbc9107118ab0214408d2612caa01d2408d01020671113b3154200489198bac1d6011d69b0478d1483004ab1209ab1d2100ceb1111a315250806921858d2ce9da2a132a6011c901848a408bbc9cc12804831079bad4201c680997921540104aa30c99d9d00118aa01d2408d030212b888fa214c0094461915b3a12612ce98155818480118e98155818480088cb190baba121014cb10c9aba1210148a188dbca0e01046831499bad4000489188bac1cc0104672a898b2d2010c2431d1a2ad300806929858a28e01048a31c79aad00008ea094d8191212804759078b29201048929878d2ce0088aa20cdbca0e00046811499b9940008ca08cf9291020048929878d2ce20046831499bad465220209567191265a60219d4509101a67675560341a5551f2ba0456c0c0011d5b40cb9b50264dc02095681914a4580209567191253234b20457c8c001a16ab8834cd8a48e7575d60341a501050355cb95d2c58ef574d20232270104e3558b85d33a29f2ba0456c0c00118eb40cbac902b5180219d250910b2844032b03393322a34bb0099b8c27598021a145091253234ba0457c8c010094549077ddb001a50bb8834d58a1220402a8e332d2342a4031c812ad31220402a4e332971cd3675560341a5028977d6433b6083004c255d3526f01cd3665220229e7030959ddc34ae06742b2ba0c56a8403004c24dd1526b601857855c55a66c300881524f536f0a3220209567191200910338979558a63a602095681914100ca2591163e9222a56a30098b8c2100903490b73696859d2aa0c56a84055192ba0457c0c05322020a967191292156a40456b8c001a4e81055b314892996a20457c0c0032202095471912,
  0xb118aa01d2408d0259934b80bac0c202052bc0c55d5cc7008251a176a255030948d8c35cdc8030969b8c35d6081180e5c2492b6f4308086ca0f2aeb61180e5d6092b6f28ddf454ce023123118106c90b2be963004453a134b2d53004453ad14b293100c4622177aa558ccf6551e0121a5ba47375560341a5239954c00bbc8c2232d34b80bac0c2038d69d0834c58a5100e9b2c33c688100c4831499bad45100c8da833be48aa47375d60341a523990a815791848b1a0013a7451189a21a205a2e22a6701a12b888fa214c8008251acf6a25500948a188dbca0eb21e202a70232a701852bc08b4d5cc0120eab0479d9481008682a8d7a2560118eb095581912100867228b6c256100c4622517aa9730044642495bad4100c4729138b2d47100c4d6071aef210086642495bad40100c4ba071aeb29b0968a80fa204612240242b6619cb10086441cda4aeb6552e242e201a4b40814928878d98e00946921f0b51a5611cab0214408d201a42551ecb2225342c013a7451189742c021a545090d2004664249abaeb0118a15a32451e7011ca1327445a27100869398bbc2a96100eac0c35de48610169b8c35d608030948a84fbc9061100c751478da48259948a80f92046231d69a811a204630810459c55ce8ca090032ad371191040d6ab8834cd8a1100a651077da50730954c00bbc8c2b30934b80bac0c2040cea9053b3148bc4f4549e0121a50090451a13b31d5ab12e242e201a4b2598aa01d2408d0231cab0214408d2040869098fa2156008ca41213b31d5019c241297929910118251ad5821d3232ce9815581848b090032a937119183ac021a545090d0284cb10c9aba128100e658c35d64871016640c35d648500823598f9229111808929858d2cebb9302496201a8d01a02411d7a299381a4013ab65118950082352cd8224f30812441c55d6cc11816741056d64a3004e2424965aab100c8242af54aed100ca2225165a8f100c824a0f552ed01182519d7922151100854a076d2ce70086142ad44aeb11810749056de8a3080854a056d2ce11812821457d2cc00086141cd44aab010d0ab9834ceca01048851477cacc6008e9a851bd1060008c8a84fac906a35e814ae401a0b03090b094f91914040c2411d3b29950104693989ac2ca00804831479ba88301d0a88979214c10110a9893b398a1200674a856c2ca]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 2, 0, 2, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xce4bb0d6cf20ce4ba0ce4bc0ce4b90b5d620af2450af24300849c09334408945a07b34506e9180553b70553a203369e04e521033043033044025c8a01689c00849b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xce4c20ce4c313b44a0ce4b312acd4119b3c0ce4b20e1e5710e4ad10e4ae0fa15a0e3407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x14169f1549881413d7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x17cdc51817a517cdc417cdc6161489)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x2c4a0628e2df2b4fde29f0f02ad35329f0ee28e2e0276f21265997254e2724428a23e8b823e8df222c4c214fdd214fdc1c53cd1f45e920d3cd1f45ea1e76dc1d9acf1d9acd1d9ad91b6ec91c53cb1c50411b6f571a2540195cf8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2ee4052ee4082ee4042ee4072d45f62d45f40ce40a2b4fd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0x515d61515d63485541504d7e504d8f504d94504dbf504dc54f1a794d64e14ce9814b27444e4a7f4e50404d64e64cd3eb4b3bf14ae2904977b64853eb47629046e4e645d0404403cb41ce9c3c324641cee143dadb42bc1a41ce93349c893319123fa76c4083d24083d43f99713ef209349d9f3319713d72093c1d9f3b05703a17a539cdc537914b38855137b9a436849c2f3252355f94348d0b33763b32033e309cab31048d309da5308d592f0d592f1da5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x5764f145e3eb54e4ec56cb135563eb54e4f153e91b53e405526405)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x5c4b1345ca70504dc75b196d45ca7f5a83ca41cf2f3c4d9359999642bc025803ad39cdc42f4dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (77, 0x3c2fac82caa98114863f99123c1c897e4e9380afad3c1cab34afac43ce4f7f199634cd937e4f2f7e4ee17e4e9c34b2467d2fad34cdc334b2527c64ec7b691b7a5d676f4d926f4dc171ad4271a74479698178e4e1664e4f77948676276c7403ce7583ad7403d47403d273d4e97275d4718f1f7084d470848d6bcd866add656f4d866bcdc16bcd926add676e996d6bcdc7554a706d9a796bcdc56bcd946bcdbf6bcd8f6cd5416bcd7e6add636add6169cd2d684aa9673c02673c1a665adb6503ca6483cb635d63635d625edb85635d656277a3615b856075d45f54e93ff63b5edf943c0d0b5d833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x8439a48b4dc48b4dc58a97a589724589724385dd6288049c87f7b686f24585dd6384114b830551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0xa253d7a253d9945d20aa4d7da95d829ad613a7c4a1945dfaa8f25ba7dde39c78246f4d07a6c67fa545b29ad6119ad60fa4ced499a93ba33e96983c30a2545ba25459906b1ea1f1fb8ddbaa9c7825a0f0fd99cbec99aa4796bc3b945b799fedd499cb359edb899df3c59c78239bd4e19ad60b8dc4d09ad60d99a93c983c349841fc9443c1978e0496bc41950dbf945bef930fe3924fca910d4e906560906b1c8ddc068f90878e73cd8dc3e48c0502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x9ad61099a912b33db7982ad2b64e97b64e7db55e1c9ad60a99a913982ad6b41f8b906b1b8fb1438e6ceeb33d34b24d27b12973b0d0cea253d8b0d61aaa4d85b0d60cb0d612a7c4a0b0d616b0d605b0d60eb0d609afc80ca6c67ea545b19ad60ea4cf23a33e95a2545aa25458ae5adaab7708adf6cc945b77acf5f69edb87ab77079bd4e09ad6099ad60c9ad608a25eb59443bfa25eb4945bed930fde924fc78c0500)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xb864bbb767d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0xc25d35c25d77c25d4ac0d283c8667dbf545cbce070c86686c86682c86685c86680bce063c57763c1621ac0d281c7f5e3bf5eb6bdd137bce073c66f91c57764c4f6d2bb351ac3f52872762ec25d31c25d73c25d47c0d284b9e803bf545dbce071baf39eb9e801baf39fb9e806bce064baf168c1621dc0d282b9e340bf5eb7be9aa3bdd139bce074baee2fbaf16bb9e339bb3520baf16fb9e345)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0xe3d610b64f23e3d60eb64ed4e3d60fe3d611e3d612e3d613e3d60ae3d608e3d60ce3d609e3d60de3d60bcc44d0dc2912e23e95e23e96dc293bdc2913dc293c51560ce0cd85e1dd82e0cd7ddf467edf467fb254e0d87707de5b87b254e1d47823de5b89dd73c5dc4b35db3d34db3db79bcd27dade1ca4ce7da4ce97d9f6ccd87708d7dadad670fdd47825d571fbcc5baacbeb1e51560951560e515605d47824d35de3d2725bd1e7d0d0e4bbcfa973cdeceece3143cbeb1bc98500cc5c06ce1087cbeb1ccdf3cdcc43e4cbe560ca8d4ec98502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xdc2a47dc4bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x51561ae7dd20f1480cf0cd07ef75f6e7db77ee6dd4e7db79ea3c3b515616e7ddfaedc5b1edc5b2eccfc7eb8fdee7dbedeccfcaeb8fe3e7dbefea3c41e98dbfe853d8e853d95150cee853d7e6aad2e85458e8545ae85459e8545be6bc30d344a0d344a1e6aad6e85eb4e7c3bfe85eb5e7c3c1e6bc34e6c1fce59f8be40e04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1176
