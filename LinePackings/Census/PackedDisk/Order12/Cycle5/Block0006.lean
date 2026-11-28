module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0006

private def images : List Nat := [
  0x100d2552ef8a5846100ea5a6919e2a008d622a917b648008ce511959c6c85090c011d3ade0604a84408cebadb003ac430912ab570231407425748cf5b100e6526919e2a5008c122d38be86a00961224f6ae0650916011919d5c601844941d74adb481a4e01189ad9420184483ad54adb27101065aa919e6a9c4e9bd5840094f0090a011919d5c64ac73ad9c401a0d50096122917b6460100e6526919e2a33a120090dbd14412215019cb9d98412250019cbad98475a062004aa4d2c010d0122576be8a008ce232d34c68a2280e65a6919e34b4dc06115489c69008d6232914be4a34a0e1008aa5da81291201a0dbd5c4800d275aab1a58415a083008ca4d6e342ce1008a955a80184c811d54aef250acc011d34d60603086509147c67671a15011899d94250a96011914cdc6b01541224f2b6061214c30090addf22281063aa919e760289011a576be88b466a7a040351a52594063a1548cf3756006115699c69a3e366a04034965059c48184893575a01561224f2b60683ac62004aa4d2c2380a65a9138d33b566e81802434ab801d534aeb2b5020088e342d55b64801a0e011899d1420089433ad35b60871ad41008a84da82014c119d3ade082280ca5a2919df271ad00090dac94440a50019cbad98412250200cca5dea00906511969c5f49ac69ad9c401a0d100d0222576be8a1328a200d0b4d2e12a88200ceb4e2c9c4e9bd1840094f1224a3008eb55b0b100c5522919df2322501008ca5dea1008a322577b6b09a471ad984019cb819d50090dbc944b2471acd84019cb9ac69bd5c401a0d819d20090dbd144019d00090dac94471a161008a955a823140b3a1548cf380917019cbacd849a471bd584019cb0094441a16ab5f241a120094fbd18480912019cbbd58401a0e1008a955a802471acd84019cb0094801a0dacdc400910019cbacd84100ca232978a66e100c822a977c66c10088342576aeae6100e55a6919e3410088342d56ae6e0100c5522919df20004623a935a62c1009033ad55a66c12250200ccaddea1011222a8f3c6cc008ce511934c6f42019612a913be48800d223aeb1a6ac040c2711969a5750388281a576ad351328a200d0bcd2e12a88200cebce2c05142611d69a4f11490a3008eaddb0952cd341634b880322501008caddea142483008cb556e75a006115499c69101543224f2b6f0259c09b15489c69041c491848a35770088e41a155b6f201a120090d7d14480a57019cb4d58441a540094f8d9842280eb326919e3490a90019cb4dd84a005222acf3a62c25140b31d348cf150054232d13a66e10112342ed2aeae000d023aab1a66c00894332d14ae6e,
  0x23aa09b15689c69041c62004aa4d2c001c222a5589d2cbac6d4d606011d3b2814232271a66e02814232271a66e00a46511968a5f402a84408d0bb5f2ab813342eb2b50214a083008cb556e8381534aeb2b502b3813342ab2b50200a44419d6aadb003813342ab2b50201240a299148cef05012229e71a62c048141220d2adc600ac4719948a5730105633a6b4c68c001a39ad2e200d000012229e71a62c01056442ad3be4a000121220d2adc6002405119148cef50a8c011c99de062020e532a79d902201d5532678d902201cc55a678d1022019355a277d1025b469bd60401a4f30215121a57de4a01046742ad5a67630212121a57de8a10112341a55d6ce50a54011898d9c620193755235de062019674d235d606010d075aab1a66c512500090dad9c6010ce65a6b1a634011521220dbd5c66ac69bd60401a4f01196119cb9d60870096855235b6468008e95d235b6867009585d235b646a100c95e2919dea60956011c99d606011523090dbd62e30054849a55a6ee0118e11a0bade48008ce232a99c6ca008d6232698be8a00914229e78cecc5100ca5a2919df2008ce511899c6f44ac73bd5c401a0d0184483ad34adb502c69acdc401a0d1228a011919ddc6201d664d233c68a011d5342eb6c9029d9c06115489c6912a8c011c99de0601854232d14ae6e1314801a4fbd60474ec62004aa452c54a84100d0bb5e82398a00911bd646040c2232979a56e156083008cb4d6e71ad3011898d14281ace011899d14205046611d35a6362380ab329138d3360a96011c95ce060588271a156ad3331012742eb1a6ac348048399548d772400a732d338d350408a309147b6f2055c4818489357703046242d55a66e0188c12ad38be8833ad00090dac94420156732671a6b0342480094fbd584756062004ab4d2c008d023aab4cecc65a82200d09ad2e2015465a271a66ea59c06115289c6900954232274cece512920090f6de062298e100d2ade28008d0611cb4cef40184c811d34aeb6a2ad1121e56c8c0b01d3231233c68ab01d4231233c64a70215231233ceca942eb351a57a04092ef0a180243cad981d6231233c68aa01d6231233c64aa46ca40806934af70216231233ce8a0088e342a95b6f203a062004aa4d2c02a91121e56c8c00089633a695b6b0b51c06115289c6940a120114fbd186201521220dbd5c62018a1224fbd60640a540114f8d98640a8a011919ddc6201541224f6de0601052552ef3a62c01156119919d5c8100d4522cf8cd8412a8801a0dbcdc40114c119d3ade08752c62004a9452c100c855a8f8cd84aac69bcdc401a0d100c8552ef8cd84008cc22ad38be88,
  0x2018a30910bd66e201ca30912bb6b00128262a5779d31bd46d5ce06011c9101c622914bc66c101c622a55bc52cbd46b4cdc6011910546b4cdc6011910124a408ceb55b061280559d348cf100a0641154bbdb2001c430912ab570bb46f5d6460120922a80b31d348cf1502022329799d2e02a82611d69a4f122ac063a1548cf3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x3a18c41cd0000d3af506d3fd40e9c0c1b53a00d3afc81d382436a73a1a75f801f4f7865bcd007d3d6044e7f0c776905d6b702ccf961529160a325d00f53c827b808109084072a1904f0f8822e76a0e54c101ea60849debc07a9de0e54ef01ea78845b2a42162800e54bf01ea6003f575807a9dc0e54ed047680824da8c1b9a5e0c5d64049827023b2d412609808e8b104950a82f50fc1504d8074e33031d18823b3c812609209369f02274a81139ac12609008ecaa03a71b018e8c00b8e0e044e9901ea6a80f5350041ea8020f5600826f8041384010f0e008786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x1b173d0d8a1907897a63c4b1e2083cd9041e746c5ce03c50432085e50932cb86c5cee3f68301268238fa304c7d14e624cbe51b173a89326e06c5cfc3628662028010fda22c499fdc3e8a721265730d8b9f07228b63d67d31c8a290f0a8b07228b43be9181b173c0eb4fe86c5cec362e7f1c8a5d0d8a19c2154b838684d1baa168d8b9f46b48c435a4641953270a8cd185a6692342e8219b4558a8cd245a668c32aade19556e0caab8057d0e82e286c1699a40c607e06303f431818d1401580a0094c4c04a62a33451810810bd72785c50d42d334a166a160afa13854555a29019a1480ce0980abc5004aa2704c9130129097a4804438fc24aa4212f48e0887200494f36221ca311953a0887294424e842000fc10007f87c122c3c161c1e0b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x882cba44160121cfca9105878882cc0441613230f3291059b88b2c32459661220af690e7e48845cec422e72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (72, 0xe86a71632fb0b1966a59656003a6be973c96cb7b712074d8528eb0296f6e1cb1548e596b1e2cb58e16bc7ec089cfa596b1b0bad6d162a4ecb15278573e962c5489162a44cae7d2a1667d00a94b985192ec95ac2213dbaa256b0584f701821210e56f3c509e26804f0f9022e79a555d82256b09953778ca7f0484ad60f29fc1294fe08c95ac1a4ad610292f0e12b582822d9dc10b14328eb061475848a3ac1c51d609256b07143dc20a1ee0e4ad60c256b0493d349c089d2e4e3d34271edb9333b509be1fa4ccf2325bb6612b582093a9c249d4e024028112014008f8cfe47c67e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0xd578766abc413486df9817480c0bbf4605b79302df79a03f8ca3ac3451d616302dbb9816fb4d01fbc67edd432a7e519bd7d8ca9f8e644d073122d918f2030c48b62613c30309e1a18507f0a989425f545b3021e0984ab48c255ac54c4a02faa2d17d7ad4c0877e5f53d92faa2c97d4f60bea8b05f5eb42fa9eb9474338bd1c085d1f8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3fe9b01f86b58a3a19a7e1ad73e85341f4299c6c627c3c4b411b18991d33d3882183274cf061b189d9d33d08e99eda74cf563e2ece9ef77146c627074cee21b18a29d33cc0e99eb251d6063deede8d8c508e964f474b4243de23f1d2c94ce968147bc4743a59c70f0a3d0e966887a96561df5de04f6ea46c6278790eb31d69cb0efb86c21211413dc051df6b284f0f8cdfda006c5da637f66d1b178746c6272786258292e588d8c518ee59da3f68a21df75b842c518ecc4b051d60a28eb081bfb3b8d8bc383631433a88229d24368e4d9e836372039f12d1c9b3cc6c6e4871dc8936b7ac9b176006c6e4270399637f66c9b174f86c62746d6f5b362ebf8d8dc94e0732e6feced362e9e8d8c510dd05a86e82d036b7d69b174486c6e3e51d0ca28e8658d8dc8cd6052a6b0296),
      (36, 0x309fb09f8b40cba774a613f63355e1b22218a10fbb1e6fecd842c51b1f8b4250b153a605bc1309a84174914cba48aa61350a28eb0c1bfb3b10b143c7e2d0a43299b2162a60c0b7806fef484271791f86b7907b0887e2cfc36b7aa9f86b7d03b03e7e2cfd4134aaa077b21001a88800d34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x11f10c28f886347c36623828811a1e248e093f47c3cf23e1e811c143e8d0ec8468775a3824f488287e44145346968ca322589175f668bafae4526dda2936e5138dd889c6ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (71, 0x289db4143ed2ca0755003a793a7fc6fd3cee20074f2a07eae7a79dc3d36a19e9e77110c7aab96bc7e4089d0018eed10bad7027520353a90149d48084ba39da5d1cf1388e7e1667ce0a94b005192e536ac3613dba64dab0b84f70042120f456f38209e26704f0f7cade726555de34dab09953760935f0489b560d4d7c11a6be09536ac1e9555ca292f0da55573422d9a810b13407eae983f57401faba40fd5d74aaae9a6be08932f0449555d24aaaeb83734b0089d349848054ba39e9333b749be1ec4ccf2a4b7b87a55573d29b5be94dae049c28ea4815cd23955090c73f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x1aaaba8d555e0ab9f9a556ed32a7b40155bc3aa9ecda34189c83f57281fab9aaade1b54f66a1a0c4d14b9cfca8edd752e74029dbb454b9d30a5ce9a3227232999d4d498e76a4c73c52e726a931cf547c978a3e4b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (65, 0xb862f85c317b81d3b616ee1f2074edd5bb87b2d39d64b2dbb4596dd82d78fd01139f8b2dbae175adf5ae7352d98db56b9d28b5ce465a73a9acd2aa02ccf9e15296c0a325e04f75a027b75013de4909ee0184241fcade75e13c4cf09e1f0955798561da9054de61586f30ac9e1e963f0f4af5e61292ed3149787422da00116cda08589c9475834a3ac2651d60f586ef1a65e09532f046af5d824cbc122b93d2c089d30ae4f490227269333b609be1f24ccf274b7b882b5c6fd58e3f4ac71f949c28f1201474c89d2863c808)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0xd578986abc5234870498175a0c0bc92605ba8302e019a041fca3ac3651d617302dd31817004d020f4a8edda5476ec25bdc454eeaae644e6a5ff1b698f2034c79014613c4c309e291850804c0899ebe73af3021f0984aba8c255e06044ce5f39c12f9ce4cc087bebde2f85ef17baf3db4176ed2cbaf5505333ac947433d731c125d1f9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x6254b6312a581859e96c34d2c6167a4b07201581cf9ec0e7ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x7eae631d6f0d9214d4c90aab4129efb36b41d53d9a6a9ef4336ad583242768dab566c909e74129ef1bfc819986f02cc37856593ccb2c9e6992164aca99f8654cf93242c6192163ec75b1f1b07f28fd4ddc77e2b2c850f0642c0e31d6c806c1fc4c75b211b07f68fd4e4477e3760fd5ce63ad910d83fa98eb4203bf15863ad0881132b031dda0c75a121fa9d08f0a17c7ea7443908f363adf731d6de06c1fcc39094b1d69718e1c3d42120fa13dc001df84884f0f798ebbf4c75d2063adf7b1d6de46c1fc6c75bf163adbd0d83fb872129c3f53921c36e8042c4dc70d6240fd5d507eae8b1d6fc98eb6f6360feb06e6958113310dab318c6d98636af8e888340cdab5d46d59c41b07f21b57c78441a0a6d5aec36ace30d83fb18a0802c5040336afcd03f42e44000f820007e),
      (16, 0x355a86b242a0d5748c06ab50f355572b3c7d8d9cbb1ec75bc164851b3242a759b5a12a9ecd8355a1c3242a38ba420a6ab43a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3560ff18111d9a5b6b26043a1309574984abbcc088ead4d99e69f1151810e81a5b6b66d59a36a6cd0b53667da7c456d2db5c28e8681f830f0fc187ab98e082e8fcbb441ca1a20e58c75b461b08408fd4df0b2c8f059647b63ae6b31d6d1c6c20fcc75b491b08448fd4e54b2c8ec51d60763ada50d842198eb4bad0e79463ad2f01132ada1cf24c75a5f1fa9db0f0a2987ea76e770e9d63ae0131d6e9c6c2104770eb11fa9be8efc56821210413dc021df84904f0f818ebc92c75d6863ae01b1d6ea06c20fec75c0563add48d84228ee1d663f53961c370d842c4f070d77851d60b28eb08b1d70198eb7543610875727a5011330cdab3266d599436af921c044ecdab5f06d59db1b08401b57c94e022786d5afa36acee8d842218a0804c5040536afce9474330d601526b00aa),
      (36, 0x355fb49f83b48ba77526abf6b355e23b5636198ebb7cc75bcc3f07661f83b659b1db2605bcc309a891f83b4cba48ba61351628eb0cb1d6f399b1d8e7e0eda4329a0b363b5cc0b796a9f1fc36ad5e1f83b08dab57e7e0ec34129f11bfc81d98a33ecc51a265a57298f202cc27896613c51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x6b8a5535c52a19211d0c908f46b308cb5984699215e4c90af7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x1bb8a96da53b16d29d9b732f19b7941eda46f46d237ab65d625b08baed845d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x39ee2b7715f5bb8ad207323d039ee839f4bfc0e7b94ddc57503992101cf751cfa63ae7d2fc63a1f00e1c24877e604c744cf63a1f0b89cebd8e87c6386d6563a26831d0f90dfe79ae273c5220b5e9105b0dcfcf46643daf321ed91bfcf31c4e760ac73ca3218f4190c7a8d57eca6abf66355e2231d11d98e8742e55b59309a88984d4558e88f0c743a37330feb956d60c87ab4643d5c722c1c38d2e89c69742e34bc071a5df990c438c8621ee34bc131e40701cf80877e7283bf30103995301cf859c4e75a073e0c1df9d881ccaa80e7c366ff3cb7139e1b1d0f01bfbcdae1d1f12aa250b1d0f05bfa8b6c743c36fef35155128d8e8788dfdeb06fea2b9105c44882df4441707703765190f4b0c87a5edfd7d36f1ea3378f525234e0891a702)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1da2674ed133b75499d3aa4ce5da0ed4ed076b76001bba00025d70012e800077543b53aa1da5d20012e80008)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1e20230f081067780833ba1da9dd0ed6ee8769)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x209e6e9034e0f7ca2f040bcd7df17a6f0164ab1d6fcec017449ed6e3e3aefad7fe7a4bcf1bb1fd0a78fd83e97ddef4beef79df77b80fbbd637c5e9b3eef589f98794fcc3cc7b5b8e3f30fa5f77a68fbbe237d419cbea0cdde9900ef4c8067ca2f0bdf2159f17a70f7c8557ae8663d7432ded6e46f5d0ca7a6402bcf1bb5e5070cf28385)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x22011d1100af28804714402bb22011e9100af78798f443d3a521d8cff0f31e77ddf4b3eefa521e63d4f4c80887633f4379d5a0e38d50cdaab8444dfc2f4d560e38bd0609b6828054c140a561552f9071c688554b842226fa1552f7071c5c8304da414029e1304b8f7c854838e34bd32012111382f7c853838e2ec1826de0a0155050296)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0006
