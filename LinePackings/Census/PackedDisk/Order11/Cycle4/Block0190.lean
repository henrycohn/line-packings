module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0190

private def images : List Nat := [
  0x69a505080e226a09d524644677aa840322a9b92338994998048a56e991808a846451f5018924098a8be4031288131517cc8c026ae11a0b98082ac0ca43da0a2a6e232271a58021a8a1490f8bc48548c06121503155811d338d2293ea0341ab4922450274608ce4cc0435142821af99140ab1c23413401888129cc9c4145448c9bce34c04851804a326e819cc1009355100a19ea120b19b2353b95362480138d0910026a28a81a482004f551915504c2010674e491b215728803288074d9582467332341008f5491348d90a394401aa91b21372880309d0990064b28a13a71200c96514075562340ad920159ac46715b040aab980ce4c58414175019c99b08243e4022a346184a448c0251917198ea08048aa48ac1c66c900128a6741820126aa200c250467466b400c28118e955690184e232909ad2243a060124aa3004628c244a15719d3608048aa880114c119d3a410664e820122a7a0d06c80243e8a2028c988ce8aca8a21427ca00334a6755820126a8a00e6544684d65430ce810029228a332ae2005044942441c401a6ca2850aa1c60288c980ce608048aa481290c3009375602522860122c9ba333b9546248010144a18488c9ed0185223a0daad2244246011eaa3048928c0245947024aa98488bcad12a5430091625c0a2a461222f2b6a47026c518488c848540c0611d5041d511a4b6950e530502010695646839020308aa515213080419d1342ae4080c22a4244a040196ea300ca11c61291099a0e910026a28a14115200cb74d82922040196eab0ceac080135125008a620469bab000906511907566694284009a87a8d0ac8801350f50a12a90065b92c14a90200cb7258cacd202386b819d54cc0461e2a1288074e8c82467991808d146121ee24015628c244c0a151c464a274c1c9a808c3cd4251010ab1d248cea20191a4dc919d8aa09c4020d09804645184929f10114c9204e342a244950301847558470274518488808c538c292215011808c946121e0010d250a086bc0242a060308e9826772a2c4900202982710083426033a04009a8928091b21372880308062564862a2fa4d31011877a84244a0c201c65d40241a8a2399389a127284061135100c4a214e64e202315030a487d5c403130a2a671808c0466a3090f04d31011877a840341ca101844cc0403a6a6412338804356506392b10086a224e82da01190c22a547c5d0a99840204a980806455372467,
  0x720503009255193409c60120aa324025148130ce850808aa4f62467a9011549ec48cea2026fa458919dc40562c9ad233b0809be915a467710155327048ce0338904098a9548c982345184878048255c653233019c49204c546a0230d2509c885440221c68524d5b0cea08048aa48819b20090fa2888a284f940066958404d548b9233cd23642ae51006200cc4094ea4e2c202b154dc919dc68304024d5440144a40c2921ed611c09d5461222030a0c23a555a4c01127472991480464518482a4f1100a7c90ca44e0008937194c8a4c2021b2a2a2f28ea98326e598040288f9d22d38d26008958394c9a58021a8a1411278102938d0a34ab0184e9b2b05952030a1563a4b2a446041a893aab28184ac0ce9a46b1180e5c28c9a4a61010d84954794061418eac96548eab939306980488086a284e449a3ab6495c1e60128021a4a139106c802240ce532a9a80449b8ca64534008937194c8a4147cc4664565402b27915169c690524f22a2d38d2e01055819489360031248131547c002255c6532691100e9a990aa4e220191551d349ea6730402455244d4c1388041a15999d02004d45152121460122cab9691ba5583080302b2688cf596280524d119eb2c502ab66034169710526d40682d2e248806468a7246712a913008f4cd80951a6121e55c2840394c9c1233d08074d4c82467]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7600 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 1, 0, 3, 0, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7601 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x363e598e9c27074e1506a4ee51f3e899a162dcd0b178664b45320d5998869a44409d86141eb2f1f0e8cdd2acb88c644d893d0b3c600158e100ac8340545112d9f4196ce77cb258123c41702b19ab9551c8ca6828c4760f019ba03141051866e80a4a893b25449e1391c8c90e80c4d893b1e307811d840866e80233740025449d121d0048ec1e843871d21b853915f4648afa304370ab2046df0f9f46478c2043a871d1e307a0e9c27c74e1563a70a71033d18e4cba83cfc763732cd0d16780d5dcac6710a0302c9e1782dc8bc16d05a0e862b07381484368981ce04a08582204e60002298818a60408740201d2f0f40cc0709adc3456e218573a0c2bd1050f63c2cef98145d2109c43504418bc1c0fde0c055b0503b1024532c0ed0240746d801c13b01535980704ee00062c),
      (35, 0x21471f50ac3ac87788542a147a0146f100d7a8457d2d40364220e29c8750e3c806c141d385a1a93b40fcfd526858b63e886f1ec746c7882ae3c414f3c287d91d840ceeb7b24873f83b9e3e1d144d08ec1ec746b6039bc149c5d4d47cfa286f7e7f37bfeb8f9f45878c1c43c60da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7602 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x64285b318a2554097b8c2503a61281ea8102e584a0a891303861281e309414d84a0885b29b1622817b1140c188a064c2503f6128208f104dd84a0c8c45031622819b09410184a0863c412b6128331a93b7184a084c2506560096baf833617030a4b8184d5c0c262d86ef16c3776b61bb95e8ee32f476e97a3b70b81b215d8d992ec6c7d7033d0b819e75b0e03ad870196c3808b5133b5a899a2d44c55663488b02a1b4da4c12ac8e45564726ab21a24ba4caaac86915d049cac434c5590d08e9c84522607ca85548532a5a2942bad4434f4a02d7b4f9cc82648d3d3242869c2c684da46b2648d3532469c9921414c90a124c890526483897498a49912124c90747cfa2a9434214a225fa4c89012648363a71fb48981e0f9f448d0b3986859d7479463a302ccd1635248802aa),
      (27, 0x358c97cc261d45e64d42f2eca8cdcd2c8ecdc43373492542bc11d9b78950aee4766e16abdb79c5e670e2ed8a457cf469c54620e29bd0714e04a8576363e4d0e9bfc874dfeed1467d67c4b53316841226080ca52c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7603 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7e32a4bf19805f8ca8afc6544489f8bc014c69f482fcfc66067e32a53f95ed9f8ca8efa610f793193bc99a35f2fc42ee87387842aab85c66dd2f8bee97bf27bc86b0fa36f078c2146c7c5f1d36a80e9b579e8cba0db7e7e70b8d3ba5f2cdb6fcfedc78296632483454f11b6fcf8cc64a0663253331926998c928cc64937931933c99a31e10b284a89397842c9bba1cdddae69e4a80f170b8cd3adf305d2f8bae97c3774bdc1ba5efc1cef9f2408ad92046deb9e36b4750bd03c610d363e2f1b1f18474daae3a6d651d36a78e9b57598c910cc64877118d9b88c719c4633894508b7118e0b85c671bc9fb2de4fa272453039229cd28761a6c7c6c1d36d10e9b6fdc4638ee231c270b8d43793f7db6fcb0dc7857663307244fc51b6fcaecc66396cb0d033198a5ac6494d63248),
      (96, 0x2540793adf2fdd2f86d127af869c54fc49ebee24f6186c7c601d36a90e9b58198c90ce231a456283e3793ee224f5e6ac3ab61d36d48e9b71598cc1a913f16893d7733198e1ac64923c4179642a0e321506224a8743c417c642a11280d73990a836c85417892a1cbc99a2218d58b0c6ac48539b1429cd8614e6c0f26685253f97385c649d2f8c0408a9f363e1b3c99a19a715b0e1719374be30b4e2b64d8f86ef2668b88bde0b85c645d2f8bd0f7cf9363e2eb88c715c463810c50e36f27ec4294b8214a5bf005320802992be9063e00a6430053267d20c84014c8a00a64efa4191802991c014ca1f48324de4fa18029923e90635609188f2631b79318e410944e084a76c62591841ddec20eef210777f083bbb841ddf41c8182084a17071f9182129cc0941d9e8cbaafc6605),
      (34, 0x2345457127ad9893d6d129fcb5d6f984e97c39893d8234e2a6224f60e6c7c391d3663929f9cdd6f978e97c9a204546461e6722e7db1127af06632744558ed624f5a3127ad2893d7a449ebd624f6143a6d551d36b1b31923da2a78d127aef66324fb31924a24f5a7127ad5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7604 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7605 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7606 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xa6a38c91d86108ec30233744492425712a24a2789e77225f1a23b0d18cdd10a86ebc6476187a5c3ca5217b2a90bd9748654438bbae50de52a90ca8a408dafa1bca5cf1368e90cc023a709e1d38555105816882c0d46114da20ed8d1076ca86ec65437633a0b1d15058e927e35933c4da49d09c3c84d18244b5b2f085579bacb7ba5f1b26b14c1314fd99ca964ce54b2e72a5993952df9ca9704c53f61c4642ce232099bacb9379409e6b14b7315027912d8091d866666b24273785737bf2c4c53f7d323f8a991fc34c8fe224c83692641b69320d997965dcbcb2ea5e59332d2cb3958fa34a488ee52447529223c93912049c890a4e44832920d4949069ca483564e41b32720db93906d484c1c08ec30a476182924259c897c6e425b2c47618826c3271c5dd763cf41f1c65c6),
      (27, 0x33192569e26f53973469cb9a3ce5cd3696e21d3973609cb9ac4e5cd8672e6b3524fcf9cb9b10e9b55874dac9511b95a88ddc5446eeaa23773511bbba88dde33192269e26b34f135aa789b7b58c92e9e26f13a1388)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7607 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x14d457ab02e9cd7de13e4909644a8b11a6a6e0d7130ceb898694352b1ad965bd64e822b234fd561662ab0b454bcb4417033c35502e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7608 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 1, 0, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7609 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 5, 1, 0, 3, 0, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0xb40f835a85ef2d42f7b840fecb20ecf6104012d03e0b6a17bab50bdde103faf004cc168507bc12489609244f049229824915c1248b60099ab004cd780266cb428465f94236d0a11b68508eb42847da8d61ad46b0f6a3588b51ac4de4a322f8b22d7b6194baac8b5a141dec8890b644486b22249d911252e4814d792bb1bb2d21d918e82eab2016463a7b231d45c8c112e054336f497fb6a4bfda1421ad0a10e8f28c5b51abfda8d602d46b0368508bb344285911226c8c74b62434a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7610 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 3, 0, 3, 1, 1, 0] 9 78 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0xc4047d62023df0c11f18608f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7611 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7612 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7613 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 2, 3, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7614 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 3, 0, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7615 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 3, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7616 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7617 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7618 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 2, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7619 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 2, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7620 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 3, 0, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7621 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 3, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7622 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7623 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7624 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x63c4d371a19e18b0cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7625 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 3, 3, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7626 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 0, 3, 3, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7627 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 3, 3, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7628 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 3, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7629 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 3, 3, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7630 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7631 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7632 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 3, 3, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7633 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 3, 0, 3, 1, 1, 0] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7634 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 3, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7635 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7636 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 3, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7637 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7638 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 3, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7639 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0190
