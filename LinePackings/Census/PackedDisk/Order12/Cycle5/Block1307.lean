module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1307

private def images : List Nat := [
  0x75593010d1b28480104a3220fa365764c48201d6a1a0b20193726b138d7783448302d4511d3202b3625d138d7701257128cfab5109d591010cfb28481200651290732d3bb646ac162011c99344830216511d543c4a30256612150104a32216a3e4d934d010115711562399355811a204620209759833ce8a854ce1011661152440ce1025661154754cc10216511120104871a8d5c2d31280441ace84a8d85cce10113611540104861a905bad33480440a8e62ad10088a332134d5d775993010d1a28482018983a471aef41014f322512b6970115430a0f6a2571200491aec742ab4484a30216611d5b4048301d451193b3848302925119174048302d451193adc02712685322701a571208f8d14c00af1550874cd8eb54027126853227012757584b6c0c8612715580fa2046aae06b3a620118974195010d3b2848a4542b3266011c9232715580fa204601a151208fbc94c01257128cdac10e81914009d3b288c00a91520879d98ebc542a3266011c9011919a6af38d779b080b2a261228fb45930104bab8c87d102b2a2601193011d3aa6f138d6d9c480ab12233aeb8cd96010cfa28488d8809b12233aab64c80b2a261228f62480b3a62342ab74196010d3a284875994010d19284872480b326612a9120189756071aef20188c12a568d10f34112009d7a288c64c80b3922342ab010d2509977a291010d050a976a24f0088c33a554de0ba3d02bc9a0341658a480b326233aab12216019559b88c012171194d7c9149a480b322612a8f011d7119556c112a3c80b2a2233269b44809b12233aab64c80ab922342eb01271658477d1484c480b326233aab102d3239493c5949a4808b2a233aeb2313574c0bbc0c29c480b312233aab00af53408b4cdcc102d1231133bd5404480a312233a6b044809b12233aabbbc80a2a22332698bc80b2a62332a903c80a2a2233269a3d02b2a2601193bbc8092aa61220d7c480a2ae61224dbc480a29e61224db0806512b073133ac1c6b32620114974048302d25119484848301d451196246f3650095b8c2b0806612a8839738a880b326233aa95459401053b38c894102a2ac60118f74d96010d1a284872480a32c612a5143c4a30254612164524d858455b8c0b3d02a49a0341652299375809ac0c264480a2ac61224f93d02a2ac601191892f3650095b8c289293658095b8c21500441a4a63a171480651288732d154480b326233aa9808c09baaa2313734802611d442ad0aacce10216611126440430a92521d642a54858456b8c082cce1025661114b4cce009958208a34002611d242a9664c04309d452216934d0101167115483a57450c56a840,
  0x8b2750104bbb8c86008a309d492217b3271010cfa284871002b3268552274095430216611d31008c81a49abaeb5323701053ab8c855a2f450456c8c08b080ada62339698a880acae6121af9d9c6a32220114962880b52261224f4b880ada62341ab7c902ad9a0341657c902a2ac6011914b080bd22233a6b4b080a5a2233a6b73277010d1a2848a3237010cf928488b080bd12233a6b419d610214611528b0809d92233aab70912302d45119180914301d6511937a880a5a2233269b8804921ec552277a880bd222332697a880a4ae61220d8a880b51e61224d32040bcaac22a2f99996101d451110a8910301d251196138c0bd26a2322911006a322b75a6913080ada703396911006ab26b75d3111804abaf164d2b6891430216511d38b2d30104bab8c8100ce512c99b2341aeee9d520232271008c81a49bb97401195838c35de485323301055b38c8232697580bac0c201a57740834d58a61a12202cf40954032330104bab8c87de4a8d0e023123b32330104bab8c86de505d460239271008e91a89bc16da28409da2e231275d60e9d8602312701194128cfbc9109b2d1010cfa28486008a309d79221561002b2a32451e76a040a5a2e22a67819d61011461152b1994101d251110308049220f552ed11804b3a096526b80912301d4511961180483a4965aab819d6101136115471996102145111292040a59ec22a27a8910201567199265a71010cfa2848732b3010d1b28487a880b4aa61220d8a880bd1e61224db8910201537199490910201567199430804b42af5224d5008c40a5571a17732d3010d1a284871a12201944095611804b424963aab90910201557199692040bd1ec22a27408c083aaa232d3a9802612f2429f1a9802612d2429f1688c0942ea23aa97890aa5a20232675d4ce10216611126c84830214511d6436b3858455b8c09980261290429f789802612ee42a5524693658095b8c2898026128e42a577540430a0c522577548062a66122d18a902bd1e0349a5b80c2849aa451e58a902b51e0349a5bc0ce10113611544b880b326612a918cd950104bbb8c8a4902b29e6011919c596010cfa284800914b3632595e74080491aec742ab4b880ab26612ad1226757580b6c0c2a9802712c8532336c8d01011571156ab88062a66122d1246975480f6a0469204a30216611d59a88063aa2342e9246f55480f6a046b880481aaa63a690104871af26c175010d250a976a1f164dd50104bbc0c89c5950104bbb8c88d142b3266011c9a4942b3226011c90388c128d1b511253c48202d281995754d0009979208a5444820194919d7201957261338d77434d01025671154]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 4 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xaa44b0aa44a080df809b9a1023c070227a1080df9023c03039ad307123d062a11050fcf048df5048df603acf9039adb023bff021984022795015ae500e937)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 8, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x1745de12bd8112bd89050fda17464516e74a15f183015ae70b21d81428b61428b7050fc50b2e470b2e6613b34213b34111a7b711a7b012bcee050fd011a7bc11a7b1103d5e103d5d0f96910f96930f96920e96a00e969f0e969e0dc73a0c45e60b4e11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x1c9aef20301d1fa1e01e96a01d9d961c99681c99671b68981a4d2019e4a91827ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (87, 0x45523845522a4552234552374552293fd26442f18d445eb843534c42f19742f0b542f18c41ed553dd6463e5ae64058993fd2623e5ae4325bea3dd67a325be5325be3325bdf325bde3cc781325df43bc0ab0b0fc23a8fd70b0fca3a8fd50b0fcd0b0fc40b0fc10b0fd83a8fd90b0fc90b0fcc383d1e39469b383da237db0236e44635a75b35cac0340a8c340a8b325e45334edc325e3430497e30497d3164eb304fc6304fc52f6f5a2e47072dcdbc2c4e832c4e842b3dbb2a37222903ae2803bd2709ac260d31260d3025008c25008b10275d1027b210275c10275e1027b324376324378a24376624376724378c239330229b2923932c23932d23932b229b27229b25219b19)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x42f0ce325dee2440423945e13945e036e4e936e4e82c4e85494f6b2709b72709b623924123924021997e21997d4845ad474eac46bdfd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x325df936e5c0325e36325e46334eda325e354ce2ca4ec7a44dc0374ce2cb4b36e04ad6d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x715d2f6e46a26d0aa96646d570736e61e3e76f4ab241f12a6e46a16d0aa86c211f6bf3da664fe441edfb41f12d61e46b61e3e66a4bf46911d86873d3679a996653d165f4ac41ee053cc78464747c3bc0b7636b4c62d88462f78661e5f55f969a609d815f96995e9d935f969d5e9d955f969f5e9d915466775defd33164185ccd2f5be3b05aeecc59e5212b3db33fd25558666e56555657e80157e8023fd257556e93565f8e556e8d556e945451d853c6805245b351d5e650c1584f6e81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0x71577f80523c838fd37f470b82773874f1aa015ae88475fe80523b838fd87f501277769182773774f0b974f1a9725be181f3dc805226050fc77f501781f3de74f1a5725be97cea1d7cea1e57d25280522e050fd27f470a57d25157d25457d25355719080522d050fd17f50115571925571917e6d5374f1a2725bdc7d78367cea225571b57bbda675c1a07bbda575c19e7bbd9975c1927bbd5275c16a7bbd5175c1685450ca5aefad5aef5b5aef597aecf37aecf45450cd57d3605aef557962f2725df878460375c1787750eb76f2fa75c08e74f0db736d9a725e0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x725e308b23c38aea1c89f0f2725e4388e525725e31725e2f6a4ed762d6e588e5234ce4c54ec7914ce4c44ce4c6876e4c4ce2e84ec7a54ce2e74ce2e9876e8b4ad6d3725e54866839855eeb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x725e55774c48a1402015f0c7725e0d46b294a0c497a136d6725e0ea0c14e925e32925e561e969e1d9d949fdc8a9fdc8d925e116e47589e5dc79047559ddd98925e429ae4ff91c4909c4ed59beac59ae4fe91c48a4ad6d195eccb95eccc1a312e1a312d99327c99327e925df79845dc97c0ce96ec5395ed218fe6148cb1f38cb1f18cb0e98cb0e81e969f1d9d9594e5211a4e8493eecc1a4e83925e1091c1546e475b6e47548fe6898fe67b90475c6e47558fe68b8e5d918cce9a8cce988d473d8cce4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 8, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xa80e1ca7bc07adc751a80de5a7bc031e93301d9b29acb69eabb6a2925e146e4751aade14904752a95da2a80e23a7bbff1e93311d9b2aa618d6a5a6c319e4e11d96e30ac857a49245a39331a39330a29248)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 3, 0, 5, 2, 0, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 8, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xb6135eb246feb51491b426c1b3c9edb253c5b1ce3ab0aadaaf14c7ae1d78ae1b23ae1d8cae1d84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 9, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xb9473aba4604b953e9b1ce38b89691b79d5cb79d7fb79d83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 9, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 3, 0, 5, 2, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xbb16a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 9, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 9, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0xdc2aa2d9e4eac724e1dbb42fdabb55c6b5c1d9e417c724f6d9e416d9e415cee511cee501cf5356d83397d7e3c2d4e513d6b2d4d5ef04d4e51ed4e520d3e5bbc95356d25d54d1f618d0849fcf465fcf4f96cee419cdf1afcb63f8ccc3f8cb63f9cae341c94f97c845ddc724d7c845f3c724ecc6b5c9c53f3ac6b5cdc53f16bd0a75c305f9c22e71c0945fc44ab0bd0a73c305f7c22e75c19f91c0945ebfaae2be4be5bd0a5aae1c18bc1e31bd0a50ae1c2cae1c24bc1e41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xe22215e10665e0920adfa71cde1eb0dd276f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0xf4bb38ea4e63ea4e8edabb46f352b9f28edff28ee3f28ee4f124fedabb38bd084ff04536ef453cbd084eee4fe1ed45b8be4bddbe4e5bec4aabeb453cbd0855ea4bdfea4be1ea4bddbe4bdbea4e61ea4e5be507e4e7084fbd0856e507dee507eae7084ee70855ea4e8de9946fe89c93e70a59e70a4fe61ca5e61ca3e50b0be50b0ebd0a59b893c9e4946fbd0a4fb79c1fb79c23e39c93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] 5 27 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0xf4a372f4a381fe251cdabb56ffe522fe2536d4e51fd4e514d4e41bfe2525fd45fcbe4e5cfceec5fbe2aebd0a5bb94738c44aafbd0a51faaaf9b9504ebe4be3f9e4c1f85fcdf7276ff2ad11f2ad13f2ad14f6a21cf6a21bf59eb4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1307
