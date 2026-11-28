module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0875

private def images : List Nat := [
  0x62a6023aa71a60a150c0231e98cd426180474533a990e50804acd9154811a308672470a8a6e3014c2251235142041c4610131299449e2f201c2532893ce26644402292fa48ce608045263490a0b019d52a66c13a640198b4c686740801216d950488100673573a00486115479e331214e300948b2602310233a2b9d65035102039845008a309107b6b301988100917aa4012080339ab9c44881804535f2a0090618489add470a640198b4c680240c2439ab9d0027100662d31900933090e6ae349c46ca3d275100014480331697c980988ceaa4ab85011119934956e121c40198b8d244040c2439ab9d0488900662df4910133090e6ae3440a060114d7ca84028c2441edacc809184853db0a20523008a6be91409460118f8d27091a88101cc228045204663e34980483008a6be5133988100938aa8683102012b353c04a204663e3358812229146be2701188119d19d56252080341edacc026208aa3a713b286510028490f1290c200d0aba624394401ab364542a180463e334890a71804951911390c30092a2a327a8f1a304022450538c024a8c48206920407308a2014c30910aba640310233a33aac046410234a8e5d66e1a62c3008aa4dc34c5860114204144449d569e7570d3161804500cc408049c54f04dc34c586011406194400a1243e547808c89c695900c82046951cb121c40198bace2244080339abacc04988ceaa56d80092309107b5752022a951e919db0a81b23088a43e930360611148780cd009122be2a00246121b1795711b133a388032ead14e060214471a0d009122be8a0326233aa92ae0064c8aa45233bc04a1848945ed5d6606c0c22290f04c0d81844521e023902342755b40a8808c99c697090e200cc5ce91011c811a135d5a0244466512b9ba1514dc602144656628b8c04288c01206121cd5d67580a6e3010a230027100662d3388011119934956e202461220f6d560048c24414f69480540c244aaf6900a718489560d855c34cd860114e121860125454414891527a467681d311a154956d0090c30090929e0209f4520d09368013d4441a126827122a8f48ced0466233aa92ada0009ea220d0934808aa557a467681a6920408388a00224549e919db499944009d0436ad34902041c45524261006441cb01262342a95b5e404d4ca45233be4d35102041c450091119d44ae6d854d24080e611400444674d255b4007808c89c695891092880ab8cc,
  0x1015480339ab4ccce6080452671a3e275526c1a48050a04019cdaa6620390a232b33c402928887d5a788050200ce6ad337c811a288662475801f2510cc48c1003e4a21989189123008a6be348480fa28866246204a0822a8f3b402530c0249e98cc6e5a6b0200cd041523090ca3ca0a0a2c2291279c06608045262f9004a3008c7c533139060114daca340448a93d233b4ce620402468a90948200ce6d6718bcea95183490002198a1228f8ce2f3aa9360d240008c72046a4573121c40198b9c6802310233a335d4489900662e2fa4a007d1443312301288119d15b66025102331f15cd86988045262fa48cd009142be2a99d8f8d1440090e33040229338d0d06204024e8a7a46e5d670200cd34182011499d1f0348801216d7d1c69880462d31a40ce1008c5a67493c558180a6112879a8a1025023080ac1cc4cce35900c941c9a9c6b341040094d7d26a150c0231f14cdc66204024e2aa398651002951111024e341746952254404650e99b848680d0a957374906a28408388ca30ca20050921e245480339ab9c44aa180463d319894c3008e8a675141c40198b4ce80a444664d255b8cc988045262fa1a4d009142be2a1cdcb4d604019ac7194400a54445869100242eaf88d2e5d670200cdab0ca20050921ef41a8a102502324a0468c219c91c00aab88c44ce3122860114d7c662428c0231f19d44aa180463e299894c3008e8cd3501288119d19ada254880341edaa455430c02424a78a083008a6be930385361148a44eca994400a1243eab80d33718046524f0115138d2c121cc200d59ae2aa440464ce34b880538c2442ad9d64f0115138d2c049e022a271a58003c04544e34b1c660804526349198e200485d61212904019cd9d22814080339ab9d0c082848934afa28523008c7a6347c8eaa4583490040384a651278c8487288034e2ca0092408cc7ae3461a22011497d25033402448afa2902680d0a957371990200485d64f12a04019cdacd2672080129b5945c68100242db2a2055200ce6ae7140a04019cd5d6745440464ce34b8c0aa848934af8981250914695f1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 2, 0, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 2, 0, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 2, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 4, 5, 5, 2, 1] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x12a8000cee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 4, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 4, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x79ec08294a18341b460a52870929408494a00300a16160079092941854e87024a5041039a5081cd30294a201e265c0c14af05129f00e449412199a06392f031c97018e4b40a00be03913d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x9456f84a2b7a23153210080407403c43e19c41d00f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0xc84bd8601efc2f1bd6178dea8bcec445e76202d15561506bb09c008c5225a827009f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (84, 0x370b209b12018d83dea4d164e359d141a0b6041e7b06504adc3306d399139acc49594504acd28256819139b8c495a4624ad33227379892b54c89cd4624ac42da92e9412b98a095ca504af730825413813109c098a5e04ba2da9309412b9c9c09845c17d30b003e16d4988b6a4c65b52652ca4f31412b88a095c2504ae42825719412bbca095e0504af12b88be1412bd8a828b45244fe28256493813049a67584b045b240acf920551c8e2b64450b8404866810ced1c826f9c4137cf219d9410ceca4826f34433b2a209bcd904de74826f38433b23219d92904de44867648433b26209bc910cec9c826f264137941f05f28f4ecb47401ea39003d0280308d847f868025003913f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x2515d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0xb70f6c5a07722d03d956419dab110fc1b07870d843955e3ab6ac370f531476aac2c55520106a4300c531471a91017d46163ea16ee4463edfa7c462538e25c99314d4c98a226851993262a2965a7e4a07daa4d891926c44693623549a185a31f6e516bc2c9158f34788ba231f6dd167d8888034d430542204d5e90a584427003e3f9aaa20c3b35026ad87f354e3e8a961ecd750f0057e7703553b81ab1dc0d5cea062e7325c63887a68c03e8c60552a03913e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x17c2694450b8d5e05c6ae833a88a1724b80a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x89386e449c47a24e2391270de561b86ab0d89d586b75112f0a88956dc3977ee1b06c6993168031a8c818d24c0c6a350b2c28832d7f42166ea0ac33d065f1582b0cfc1586460ac32505618a82b0c5bfde15206e3ab01728d7fbc292b0dc2d586c4aac35b87eac93bf5644df6e2d6fb71867c4248bd9f695eafbdef285cb561b862b0d899586b72a4300b52202f3c1c955dcf918993149031a8c018d249a616fed30ade6c0d3b368dc0dd851f4ec28e17525b315c6c9cae365ae81b1e6d1b81394a3f5cc172ee52c2b712f1b384c9a9be353ca62bfd6e9d03374a979b46e02d82a5b6b01433501610ea0626d30a86630f9395c6cbd8c3e52d00ac56707d93302cdcb296c8ca00a164052fb187c8d88006e8f11766188b330c45ad8622d2c311636188af3042c2872007c050060),
      (50, 0x25250592658e74c98b0458a3e62c51c12a4b656fac8f449c321586c4329282b932c71a64c5853262e70b28fc922c8ac9166e12cb5ed05619382b0c637d670e46e298ac361f90ac8bc856441f6e29adf59208fbecf2b0d8814c51d31c70724c989fc683e0e341dcb1a0f695f07b2af83b91ba1ed8ba0a758c8529c6429cc8a170a090cce88956ec3978340c6a380634948b146f458a3c62a96b9154b61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x4c831e90230a081184f13800a9fc60c5061c3e7f18273b80949dc04a2621a712f007635890283052ac144a5f2d911e07899783052c0144a6c7316c43887318c84bf90230e2039126)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xb118065853b0ac480bf614c5aaf3772549f6febcddc754812faeaa015755012b6629b586d14aba2379505198a828ce5414589ab1234d589066ac46b356233a93edcd5204a6a4fb6f5173b4a788ba53478327a67fd4d444b9ea68652d785a92ee354b3ec4a4a9f3a90bfe94c51aea44053a38d7c4edb0ce76d8684d1e309db6154f4cfca7a67d73d4490521693a2ce80288a7d93b6bfb9e99fad0c2d827a67f54113b84b2d31a5036da76d7d93b6be19db5f5cfd9a5676d94a8b5e1748ac6da3c454276d9488b3ec63a822aa98af5d2272833542f79aa16dcf4cf866a861735430882a124a5035660a848d05424882a123c15086676a3e93b51a89da8f4a3c452a76a3e68b3ec53c01a692c1188ea08a3390df49c86face437ce721bd1051c529b0b6dc1471466a3945351c9e),
      (34, 0x2b662a37565e2b7a0aa5bd304c2a5892ec28e32ca5aedc9c4bae4e258ea3eb8052823d6cc512e0ff2f6f4155b7a60a054b129ca58496c5a7e9ab1164d588966ac44735621e9ea243dad63ced2e2b53d44950a9621b983ed6cc2ae85711892b88c415c45faca163f650b1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xcf8d3be742b2dd473f6682c2c079ec14f53428341b4d9a2fffcd1802e653b07329d93977f177b3ed8e5dfc672efe35944651bca7b602941bf245e0b112ad7872ef0e41a8fe7a68053d44979ea24d63905c71a632b0561ef82b0f841587660ac3b50561d082b0e8bfde1d1fef0f0ff78767fbc38de51d12f29ec20a5071c541cbbd9f6b70f14ff888c467c41993d9f6cb0f1501848ccfbca3a35e53da014a0dca43335522206e0de01702fa033d33e49ea2444f53421485ff2a44052a23b83dfe30367a67df3d448dbeaeec5f576ea76d7b53b6bdb9db6484edb23676d91d3b6c8fbca3a2de53d9014a0daa42ff8522028cedb06a76d8373d33ee9ea2465e8d5da0a855d0542af82a1494150a4e0a851305428a9da8e4ced471a76a38f3b51c882a1405e53d76ec3b99051c77),
      (64, 0xcd1808668c00b289d98df5947cbbf4cde53dab645053b058eb9e99ffcf4d015d453b70561f14b2d1ac15876e0ac3a4df59fc7fbc41de53d7d2cb477af7f36d6bebc37d652356ff35794f665315eb6adfe727a67bca628d54e38a5cf4cfa27a67ef3d33fb4b2d175f577da76d7a29158cf9db63ede53d8d4c51a93b6c109e99f3cf4cfda0a856105429582a14a4150a2e76a36d3b51b5bca7adc1472020a38ff051c7a8d066ac6832423419951a0c80d484706a423c74c21a0e243ca710eb369443774415cfa01fcd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 6 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xee30e3f7109fbacc45aea4b62b938a8f59887e6ac45b35621fb4b8a895c4657b49d975e6ee5ecc08e7598908a828bd356242aa408e5346c91d496c6e81b24e803209a04657a8ddcbd3145ee80235f388363983f77cc1fbde60fde6807f1b983f7dcc1fbf2b88cc7187f5f8c3fadc61fd8e30fea95051778c3fb5c61fd9e48595f307ee8ae3663ca0193e487887187f6f881305c3018d4788a9a3c452d1e22a28f114e45ae4d22cf44380d897c06c4abca7b4a2d725d167a1bbe75257fbc355e53d7916b9328b3d0fdf3a936123346f29eca8b5c98459e874edb15676d8ad794f62cd202d6f568a37ab44f7d3e61b7a0a8029411ade82a357446ddd02121d41148ea08adb9042bb7a607dbd3040ea09a7b70da22e0be550c2d87681ad3b40d65da06b36d035a3681ace16007b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0875
