module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0039

private def images : List Nat := [
  0x71a040090dac94a148c023131a39f21b2914acc02284c3008e4ceb0730ca200488ceae1508033131928048184872e7464e27551ed40804009c4019898c942440c0229f5931d00564a2246768052200cc4be0a70aa0332698a89414c066452f5100490910ab56e309123008a7c68c12146011919d5c67304022a3592048a80ce9ae2c249e3652295980433a001224da28827540664d31511c08119548cf350aa86180453e3313906011548cd82829c6011899d40680048935ea255e364a295980412284019cb8c98ca99440090f8cc049184883575726237526b698048a4ec9d5ea1008070a8c22a274cd028180453eb26100a309106d66e40a460114f8d188128c023233ab9f13aa556a0402008a408cc8ceae009060114f8cd824408033973a3004a2046645737008c408ce9aeb01290401a0dacdc252184019d38d142a1804645337004a3008c8a66e20188119d35d6158344893cea2000264904544efaca0d1228f3a880019881008a7ce0078d928a566010106891279d44001865100243e33a4a20229e76a04403208119cb9d40032880121af8a050011527d186122440198fac14815404549f16188090910ab56e3008a119948cdc8409c601150ac984028c243ab38b0808184853a92620503008a93e8c20146122156cdd091a881008a7b5ed3c2b2510024090e200cc8d64a00906011527c586831020114fac8ce6204022a5580914200cc8be4a12a04019d54cd867208012a919b04a4100675671608102225569dea650ca200487c6624394401991ac986a0804545f2440d5009126bd444c46e9d56d30090148067556961048538c023233a89c861804546758bc6ca4d2b300803304022a2f92010349020114f6900a6184874e3420148119948cdc24394401992ac0487100664e345008e408d05b6b2012823322b9b90014c066452f51271055c6121a5582209b8c2434ab74c1581848695748826e3090d2ac809184883575700008b8c2434ab40a4022a8f8b0c4040c243aab9b00091848834ab7100a7184883674ab26022a277a040121860114f8ce8c9808a89de810193011513bd02012823426b6bd1490984019cb4c654041023396568082a314893cf120150309127b6ad93c48a44ea20000130803396988082ac948834ef008138208a79da02544884dab71804a08ce9adb0400110114f3b502202a24426d5b8c81398601152ac40482902332547205261804542af,
  0x3da79562a200488cceaa3da810080231c811973ac0046204672e7580092408cc5c68e33204009127d14a1500464533719869080453eb042055019d35c58440a0033aab9b08e34002449b45124d35102011517a6a764e2f50804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1560 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1561 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1562 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1563 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1564 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1565 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1566 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1567 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 1, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1568 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1569 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x21428010a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1570 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x61428030a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1571 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1572 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1573 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1574 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1575 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1576 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1577 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1578 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1579 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1580 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1581 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x1433b00a19d6050ced)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1582 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1583 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1584 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1585 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1586 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1587 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1588 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1589 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x443dfc1c01380b0f9c06151d82caa40112294060f32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1590 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0xa03df02c8776264d0912804f089303444981c2004d20f897d87069943636ec1915990b0acc05494d4252254060e54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1591 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1592 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x210ad89045544822b5a3f0a800587cf0d8b890684f34362e251a13d00f00104744f4a34279e1a13cf8e00a046c5c663427cd1909318c2451c5e19de2f0f7003076f8183d7858173e2a0166)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1593 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1594 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x110fa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1595 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x3f85399fc294cf814ea7a0a153c85701e429a45815e0761a813a1b871cc7e9ce014c06f00463617869a8a0b4d4505c420b492793669a02984ccc10265841121078d1896554be62f45f3179308a921442f68be62f65a2afc2e07bc168abe8b455f04f26cc2c9d0795e0b28a87e145358f52888bd93c9b2c9e4d944c02c32501a61202a1c8e150e440ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1596 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0x4487c2a243dad121dcc700ced43050a8bc49210a1ef62f0fb41789140bc43dd041e0e820f954085911cc7e60e014fa510bd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1597 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x1761eb4bb0edc5c07ba910339d6e2186b70efc1908942d475e16a87ccb220e95885b42bc0304d44fb86a27dd560d7daac2bb9522266a671c52f98421442f0d48b4e85c0f2651b050a8d81b49e4dbaa340f729ac7914444dd22060ea1044624053e274d4413e578225003c4e9a811703aa13a6a1a9d35014d0a9fa64d6d52c04d89502474981a4a4c0d2122060c8e29464687a70a03e845055288b9149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1598 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (73, 0xe22a8b70858737c6c41b855e8da3a05059549b649715ae51d8d40bd86a05eb1b0bc04d450484f26d234056a999828ccb0820421102312cb2314d0358a6814c5449e36156813c9b38cc81f2d26868629a073442d8d8a681ecf124a2c9788970367cb25e24592f10279368964ab8caf0596cd5e1829ac6e14445589e4da04f26cf65815f1a89cdd924b829936fe4c9b7eb14c238d44fd8c61a71560eaca99c7458a611ec22bb61118b497034004462da22316a27936d888c56d326c385111354a81228800c74400630a45a5f2e06c1b060ae57d030e4f26da5eb2e014d6374a2226c910448)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1599 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (93, 0x7322f18c91e44648f1e32478d1923ca59103a2c881ce2c423cb220728b108ec58846d6440e316211c8b108d458845d64416cb220b759105ac5884896441691621218b10902c8830564418116212a59105fc5884a62c424eb220be8b109445884988818f11508dc2206391c03d9e261dc3130f6143053944429462214de3f0a830587d01b0bc021e585f0d5a7d86ad51b14d0318a893b0a27fb7d92e5c14a3920a51cf0659597d92e542163d20cb2b9052bf87ba7b6c0941b0d85dfefb25c9333037c0207058a6816c5449c7f94ab888c5d9f64bac2231657d92eb888c51444628c2231387eac6bbec9755f2e252f971327ba38f3d0366de41626f020d1770040bb42969d43e76e800312888aab9845e5cc22f4e611757308b939845b9c816083c003f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0039
