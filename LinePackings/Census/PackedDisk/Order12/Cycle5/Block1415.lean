module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1415

private def images : List Nat := [
  0x100cc411d0bd66b6008a309d0bd66911804732d14ae7530804722d56ae71100cc412127deab31002732d48a66b3080463ad0aae6911006722d0ab66b3204084aef695751d229bc9e60114d32040849d76957532040b3a7569571130c075a714957532040742b7695739008a40a0eb55a7509122018ea5e2795de7855481008c909102014ca5de7011523098ea5e298dde7955481008c0308a11913ade0fbd5e784d481008c01848231559c6cf62880b522f38d339008a40a0eadda7509122018eade27bd5e78cd481008c009102014c955e730804a3af06ae691100692ad14bead11006822d27b6ab008cc51250adde930804742d26aea99d5238dd8e3008a1180483ad34aead11804442555b6ef5008c40a50adde71100642a548beed6288075a7138d350008a40a0e9d5a71408042a5779db558ead9d926011d185448301ccb4d653404042a57795b533840822b769573120c083a55595b7448d01014ca5de5848ce1010aa5da510248858cd2add401046522556bef10098433a134aeb7128c044255695f701046822d35b6afb40ce1010a955a5120805329389df72024aa5d871a62e120805325789df5011029415569df76380430a12baea9011025425569df7740d20088dbd149b8e29ac9e60114d14954010c98d9cd341d6010499d14d854ce1010a95da589eef9d1220118b98eab8d9260118f1280441a13ab6ef12006512938beed018482298f8ced50304622155bbe51808c0b3a49595b44184092af1795b581840922ef6957548eab9da260118f88e69bd1e60114d018026128f8a66b0184042a51795b5038d00088dac94900e29ac9e60114d30102849cd2aeb64484a3020eb55a5101c68590b2b654600c2b3a8b2a632808c0732b349577408c083a55595b7940ce1010aa5da5101449510f3b6162280261a969a62f1400651113bbe8d12154010d19d9cd14112010cfbd18b01840821d5695730184042a15795b3040ce1010a955a5101c64424b2b6f430102742cd2ae740104a321d56ced1708c0b32714957571840822b7695731014444a0f3b6b6408c083ab3595b7008c043a13595b51280441a169b6af51040922f569df1008c0732714957501840722756957158e69ad9a401a0f758d00088dac94934002611d69a6ab32002712169aead50880a325149df72028c95d4919df0858ce1010a955a512006512548beed65804309d0aae6948e71ad964019cd89e69bd1e40094d5088063a9349e3784848301ccb556533802612d48a66b1380641212bb6ab03004309d0aae691200471ad48ae6d010c2932f15a5f5120c083ab3595b750880932f149df5010c263a935a637,
  0xbc8808554919dae92880b560919dae0115211911bd1cda288095e0919dae122162014c955e70115240a0eb55a70115440a0e9dda7320409520f69577909100188bad98f9008a11911bd5cd5008c11913ade0f130c0b51d149573130c0b522f495733100262a977a63330048611d19d6eb30048612cf8ceaba19d60088d9c1499c523ad964019cd030809514919df0100cc4120fbd66b53080a5a4919df092880b520919dae028809520919dae30048611d68ceabadde79c1a40090b819d61010a955a50008a119119d5cd1100642a177b6b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x129a1911e4bd10463d0c14ba08a8670b2a5c0ae84d08ae7f09542d0e244e0e24520e24500f12fc0e1f8608ae7d0e1f8501462007926f0d45c00146150c14b408a8650b28650ae84c0953f408ae7b000d9c0792720605fc0501050007550487410146810305a0028d9401467b00076e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x10460c08ae781453fa0e245b0e1f8f01460708ae740953f813a10008ae760e1f9208ae72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x348bca3f2469348bc83cc60c3b472f3e646f0606f03e63ec3dc58d25d042248bc90500fc2101fb21018e3cc63d3764bd361a193b46db35ccee3ad08008a86335ce5035ccef3986ed35d0ae348bc638cbcb37638b361c7a08ae6f35d0af348bc73381330500fb32049e13a10331819b30804c2f508025ccee2ac6db1c144608a8662f500208ae7e2ee88b2acfee2ac9b80e24510e244f2935032d96da2c06ed1c14571d85f608ae7c2b8a722acae6292acd28125a18c6070d467d2775af0606f111e38b264bcb25d0ae248bc62301330500ff22048b2101f621018b18c6151ac5c01c126f0d461c17f5aa1ac61c20926f1f45c01e46151c12721d85fc1c14591b168e1ac9481500ca0500fe1983621680580486c718c67b17f5a916804b1500cb),
      (61, 0x40646f2ac72f1c145008ae772ee8302ad0472acb2e0e245a29350b292ae10e1f8e17f5af1ac67d1c145108ae732ee7781acfb61ac95313a0ff43b4371d86f02b8c132b8c121d86f12b8c141c145e1d85f708ae752b8a732acbe5292ae20e1f911c145f1d85f908ae712b8a751acab035cbd235cb1d25cbd2361c7708a86435cbd308ae7a35cb1e3f24663f24653f1f9d34879c34879b34879d34879a24879c42866a35d042348bc941c58d4063ec361c7908ae7035d043)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x53209307945e451c7e52aa424ce9200794500c144d56e783129c790c145b56e7d3502ae350264f55a080129c770c145235aa2c3f246748931207a090079457451c7d02a7115469230794460c144135b0ed13a10153209007945f451c8052a79b4ce91c0794510c144c516872129c7a0c145a516918502ace50264c4f1aab4e8d9c0020730794594d9b000013224ce9164b85bd0d0d9402a06c00133e451ca3492a740c149e4a1f90451ca24927f3358f6548874c451ca54727420c149d4693f0451ca044930944930c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x605f70605f60605f9570b0e570b0c570b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x6c2108678941700f1c6e085d6f1e686f1e67689495662d6c68943b678942660f5a678a235b8f406e085c6e085b6e06c86a1e666d05ca6400596c21026c21016a1e646b96136a1e656916166894105bccbe689432689492689498662d43689442678940660f21660f636085d06520fe58805f64004c6312556245eb599c85599ca86107826085f560861a5f3c115f1a005f29065bce935a4aa9599c8959afac599cab5eafad5d8b0f599ca15ca7f45bb1e65a2706599c7c58808f58807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x6c246167893e700ef46e08626e06cb6c245967893c5b8eb06e079f6c1f9b700e676e08606c1f8c700e2e68943f67893f678a205b8f126e08636e08616e06cc5bad1968945367893d5b8eeb678a1f5b8ec86e07a06e079e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x718ae17188c77187786e08646e06cd6e075a6e0ac76e0aae76866d771c78718ae07188c65b8ef07187776e07a176866c751c07718ae47188ca660f597187796e085e6e06c96e07596e0ac66e0aad72190f72144b718ae27188c8660f207386ed7412097219127385f5721458718b03718b02718b05718b04718ae37188c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x7a948672209160861b7912685880907805a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x7e165d821f947e16558b9e648d9cda7e16016c1f956c1f946c1f938c94ea7e15fb6c1f886c1f8768961e68965d821f956896016895ed7e16617e161968966e6896608b9e656896138a0dea8605d1870e1e86064289009d8806ab870e268606418500487e1660821f878496167e1613839e65839e646895e87e166e689619689661689655821f886895fb8180488007557f05977c12267e166868962e6896687d87557d86337c12277b0619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x941cda928642918e1e930dea9285d17e15e87716167e15ed7514ea928641918e269086ab8e92268f85978e9227738619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x800633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x99862e9a05b49a062e9a063099863096873e9706c297073a9805be9687279805d29687429706c197073996874c958b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x9b059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1415
