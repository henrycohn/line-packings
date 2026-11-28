module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2478

private def images : List Nat := [
  0xa453661012508ce00904552e77c66c0453461012508ce0018233a855ce0812140232d1a4dc601242442adbadc6a4536610137184a30212b55a3595e81220033acbacd84019c464ee34c68a00a8455a277a66c00a0033a6baa5847418022ac79d102b4534610137184a011c2342ebab6489c536610157184a0398022a878c90204534610137184a00206955a3595e8bbe878aa602312303e878aa602312300140232434c5c665236510137184833ac20115165248bca02451477b08095deaa204d81804ada0674d834a8801008c33ab042e76959eaa204d818042004e33234526767da3451013618480205495de569e2a01142442cd955c6959f45101161848008c444aed83e8abd1f25101161848b51f25101161848652c022a477c10290088119d662eb09090401995746ca84ae2451477b0808d1eab204d91804a0904019cb84ecc5008811a15736f212900232d1a4dc61220022a8f95986a3236510137184850904019d584ecc1410033acbacd8401146121d584ecc341c01228d9594433ac01224d8514413a00332c99d14400904019937468a659c022a878c902008ca2224d83ef4b49eaa204d81804011461220d956ce049eaa204d8180400904019cb84e8c85aa674d834a88000088119d362eb0008ca22215736f211012429f789db52018aa46e33be4848e6babae0341a52028a93ee33b60820152a3ee33b6080114ca46c34cdc6addf2510116184888ee99b2a03396500e299b2a0339651a671b3280229e70128cb46634adc60104e342ad5a6760104c33a755a636b49f451011618482014ca46c34cdc61010674ee55c68ca59f251011618482028cb46634adc67d23651013618481020675ea55a66c01054449eb69e361200a2323599df601142442cdacdc6008c4652e98be4aa5df251011618480090454ae77c68c051f251011618481410022acfa4d86141c0332c99d1440104c33a6baa636b3e34510136184820142442cdacdc60118233acb9d6082018233acb9d6080104a449f769e3400808229f389db4989c601150452cc70a0601152452ccb09c60115044a8c009c60115044a8c2018a9c6e33be88201548bee33b648bd5f251011618487de34510136184895df451011618480114c8cec34d5c6b55f25101161848a3e4810090331560118e9d6e34ae06bbe345101361848a3e365101361848bbe4810090331540104685ead5a66e03e345101361848bc9f4510116184801048a5e2d79e6aade081008e331520104895deb69e34049f45101161848055f2510116184895e081008e33154b56081008e331520104675a6baa62c056081008e33152001f25101161848,
  0x8bec79aaa02312310106936ef2aeb0011c2342cb6d64848ecb9baa0341a59c53661014508ce1220033acb9d184bc53461012508ce008c4756eb4ce2c00904546ef3ceac88ec99b2a0339650024453ea33b6081aea99bac023227201ccaa66b19e362020c726ab19e76011c6856e35b648012c674ea35b6081a66babae0341a5bc534610137184a12140232d19d5c601a84646e34be4a00e6baba00321a50120234aeb6be889516685dc34b0807598022a878c9028d93461012508ce10106756e55ce2c8dd3461012508ce5098023ac99d6068d136610137184a48eb19b2c0229e748e71b3280229e740a0033acbacd843020244ae56be8ab398022a878c902a49e2459478b0801024e342e55a6ac0104c55a6f89d358d934610137184a20182552e78be482028254ae77b6088dd34610137184ab453461012508ce8cd3661014508ce008c4652e99c5ea]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 4, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 8 222 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 0, 7, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x1c8b8d1c8b8e1b8cf61a88d21b8cf41a88d019807a181134170cec16940b159c6e149771138b7212940a0580f9111e511090e00f9c6d0e9e510d1c6d0c10e00b81660a977009913408140b078cec0681260100f80580f804177103140a020b720100f900800b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0x3397953397960a974533979432942e3294903094603094613112033094622e9e372e9e342e9e322e9e392e9e362e9e332f93342e9e352e9e382b1155159c1b159c192d1a7c159c1d159c1a2c8cfc2b1151159c1c159c1e1497462a131c14974406812206812406812328946420931e29131f28946327931a2681000580ec0580ee2681012681020580ed0e9e2a0e9e310e9e2f0e9e2d0e9e2c0e9e2b258a5a0e9e300e9e2e229c8b229c8f229c8d0f9c140f9c180f9c16229c8e240a430f9c170f9c130b815a0b81590b815c0b815e230ba8229c8c0f9c150b815d0b815b21076921133920876b1f933b0080080080070080091e8c561d009800800a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3d0781159c30159c2e159c2d3d134a159c2f3c1485159c32159c31159c331e9b3714974914974b3b89152894711293ca1293cc2894722894731293cb3a93d63a93d714974a149747258a4414974828947428946e1693cd28946f240a591293c90580ef0580f40580f30580f10580f02894752894701693ce3a93d80580f23909653800830e9e430e9e420e9e44378f07368760229c970f9c290f9c250f9c2b229c98229c990f9c2a0f9c260f9c340f9c350e9e3a0e9e410e9e3f0e9e3d0e9e3c0e9e3b258a500e9e400e9e3e229c90229c94229c920f9c200f9c240f9c22229c93240a4f0f9c230f9c1f0b81600b815f0b81620b8164351076229c910f9c210b81630b8161229c95229c9a229c960f9c270f9c2c0f9c280f9c360b8165340abc),
      (19, 0x3f0f7c3e0f4a3c09112894652894661693cf2894671693d01693d428946a28946828946928946b1693d11693d21693d528946c28946d1693d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (81, 0x472941500ec9580a214729094729824324935987af502d37598869500f13580a2254aeeb54b1634324ab51be9754ad45548f245809434d9a0847293e47294047293f47293d548f675a13f557a8f757a8f847297f47297e47298147290847298047297d563869502d5b598867500f41580a2457a8f6563891552f8154b1d251be9553a70352878551be9651be945031e74729114f27984729134729124e05f64d9a144c926247293a47293c4b0a6647293847293b4729374729394a007b491c68491c5c4889be47297c47297047297b4609b445025c4400a743219c43219e43219f43219d4321bc4321bb4280624185d3400c1d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (77, 0x69be983397883397a43397893397a53397736812653397a333977266286066285e66285f5b94a763295e6329605b94a863295f28941f2894876329146329165b94ab63291528942128948828942228948928940c67a8f56628a76628f36628f45b94ac6628a56628a65b94a963296a63297163296c6329735b94aa5b94ad63296b6329722894202894236521e36521e26521e16411fc63296d63296f5b94af63296e2894246291e65c9485619c9e5e979e5e979c5e979f5e979d5e979b5c947f5c94805c94815c9482619c9c609c325e97985f09ac5e97995e979a5d89895c94785b9477268103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9543fa9543f89543856b03306b03319441e093455d93455c93455f8ea8e63293f391455991455892125891455a20875290d42390d4088fe3228fe2ba8fe3208fe31f8fe2b88eaa6d8ea7e88da7402f93368c499c8c4fd68c506283e30f83e2aa8bcfe88bc6d783e3068bc9b32d18328a3aff89c38c88408887df7086e31286e2b085541b84463883e3072a12f7824560814596209318801aa97f45627e96d57d035b7d035d6f03227d035c7d035e7c804f7ba7377a140779e31e78e11270e48b70e3fa772783772d8270e48670e3f8774ad5240849774c907649aa7592b66e84867403956e84826e8475733f0d7342e070e48c72e2ad71cca26f031e6f031a6e84876e847770e4876f01e46e84836d846c6c2b226b02776b02786b02766a8015),
      (96, 0xaa4030a9ad1f7f452e3d07533e4b37a849503e4befa84aad3e49db3e4b04a849443e2a4ca8270c3e27c13d13197342dd7342d783e31083e2ab8a232f83e3096c3c646c3c636c3c628245377f453aa54534943b047f453ba54535a7454da7454e99a7dc82453881458ba6270981458c7f453c24084fa545367d03566f01ea7d03579543f79543fda4401ea3c00e6b032fa2097da2097ea2097ca10050a0d428a0d3f3774b28774cf99ae3089f516c943b05943aee72e3119e60399dd4389cc6239b4ffa9ae30a99aa6299a89179e32179e2b970e48d70e3fb772a387730fc70e48870e3f9774bdd24084e774e5b764fe19845b86e848497036a733f167342e370e48e72e2ae96dc8370e4896f01e96e84856e84769543fb9543f99543fe9543ff),
      (13, 0x81457081456d8145723e31163f2d967342e781457181456e81456f8145738145746c3c5dab40dd)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2478
