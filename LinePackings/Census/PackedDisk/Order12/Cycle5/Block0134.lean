module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0134

private def images : List Nat := [
  0x3a062004d5526902eb01a5c0232670089633a714adb5b51c061148944e340a12011477de8c20152122076deae2018a122477deb040a54011477c6cc40a8a011878ceee20154122477b6f001052552ed79d3101156119898ceae100d4522c57c66c12a8801a056de6e0114c119c99d6f0752c62004d54a29100c855a857c66caac69bcdcc200d0100c8552e57c66c008cc22ac99c5f4100d2552e57c52c6100ea5a6b48cf1008d622a898bdb2008ce51189ace365090c011c79d6f004a84408d175d6d03ac430911955ab2314074254ba467b100e6526b48cf15008c122c79c5f4a0096122477b57050916011878ceae01844941d5ba56d81a4e011834d6ca0184483ad3aa56d7101065aab48cf39c4e9bd58e2004a0090a011878ceae4ac73ad9cc200d050096122878bdb20100e6526b48cf133a12009056de8a12215019c55cecc12250019c55d6cc75a062004d55269010d01224bbb5f4008ce232cb9a6342280e65a7548cf1b4dc061148a44e3008d62328b8a5f234a0e10089552ed1291201a056deae800d275aa558d2c15a083008f6526b342ce1008954aad12250200cb656ef0184c811d3aa5772280eb327548cf150acc011c79a6b00308650917a3e3371a15011834ceca0388281a54bb56950a96011878a66eb015412247795b01328a200cf85e6912a88200cd75e7105142611d0b4d271214c30093856ef1490a30091756ed2281063ab748cf30289011a49bb5f4b466a7a04401a8d2594063a12aa467322501008b656ef7560061148b4ce3a3e366a04401a4b059c481854449ab25140b31d09a467a015612247795b083ac62004d552692380a65a9289c69b566e8180a121a5801d534ae3595a80088e342c9aadb201a0e011834ce8a0089433ac99adb071ad4100895426d2014c119c99d6f02280ca5a3348cef71ad0009056d64a40a50019c55d6cc12250200cb652ef0090651195b4e2f9ac69ad9cc200d0100d02224bbb5f41328a200cf85a6912a88200cd75a719c4e9bd18e2004a1224a3009175aadb100c5523348cef142483008f65aab322501008b652ef1008a32251bbdb59a471ad98a200ce819d5009056de4ab2471acd8a200ce9ac69bd5cc200d0819d2009056de8a019d0009056d64a71a161008954aad23140b3a12aa46780917019c55d66c9a471bd58a200ce0094441a13b55af41a12009457de8c80912019c55deac01a0e1008954aad02471acd8a200ce0094801a056d66e00910019c55d66c100ca2328fbc533100c822a8dbbe33100883424fbb5756100e55a7548cf110088342cfab5730100c5523348cef0004623a8d9ad311009033acdaad33,
  0x2018a3090f85eb3201ca3091195db50128262a50bbce9bd46d5ce083008e101c62290da5e33101c622a4dade29bd46b4cdd03008c0546b4cdd03008c0124a408d175aad61280559d09a46700a0641153a5ded001c430911955abbb46f5d6483009022a80b31d09a467502022328fbcce902a82611d0b4d2722ac063a12aa46723aa09b148b44e3041c62004d55269001c222a4dac4e9bac6d4d6123008eb28142322f38d33028142322f38d3300a4651195b452f02a84408d385dafab813342e3595a814a083008f65aab8381534ae3595a8b3813342a3595a800a44419d1b556d03813342a3595a801240a298e8a46705012229ed38d3104814122076956e00ac471992a452b0105633a6d5a634001a39ad317100600012229ed38d3101056442ab69df200012122076956e002405118e8a46750a8c011c74cef02020e532a33cec8201d5532633c6c8201cc55a633c6882019355a233be885b469bd60e200d230215121ab2bef201046742b76ad3330212121ab2bef410112341af2aeb650a54011874c6ce20193755271aef02019674d271aeb0010d075aad58d3351250009076d6ce010ce65a7558d3101152122076deae6ac69bd60e200d201196119c95ceb070096855271adb28008e95d271adb47009585d271adb2a100c95e2b48cef60956011c74ceb0011523090f6deb130054849af2ad370118e11a095d6f2008ce232ab4ce36008d62326b4c5f400914229ed3c6765100ca5a3348cef008ce511954ce374ac73bd5cc200d00184483ad49a56d02c69acdcc200d01228a011878ceee201d664d2b19e34011d5342e35b6489d9c061148a44e312a8c011c74cef001854232cf8a5731314801a457deb074ec62004d5522954a84100c985daf2398a009078deb2040c22328fbcd2b156083008f65a6b71ad3011834c68a81ace011834ce8a05046611d79ad312380ab329289c6960a96011c74ae700588271a12ab56931012742ed58d353480483996aa46b2400a732d499c690408a30913a3db7055c481856449ab03046242cfaad330188c12ac99c5f433ad0009056d64a201567327138d3534248009457deac756062004d55a69008d023aad5a67665a82200cf84d692015465a2f38d33a59c061148944e3009542322f3a67651292009077b6f02298e100c9956f1008d0611d55a6770184c811d79a575aaef01a5c023267040c271194b4d2bb01d32312b19e34b01d42312b19e32702152312b19e7675a0061148a4ce39c6ca3d5802392392ef0a180c121e5259c09b148a44e3981d62312b19e34a01d62312b19e32a46ca4080e349a5702162312b19e740088e342b34adb7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x182e7a1828641f4bd31f4b1e24079b24079d182e701f5043240bca06cb2e182e7722683006d047218c13218a7306cbe5182e7506c9b8182e7e18286623500222688b06cfee218a7206cae6182e7c1c145b2067d31c14521f2a2c1c145a1ee918182e781dd3fa182e76182e7f1c14ba1828671baa5c1a684d19542d182e7d17a46217a46414a64e0c33460f3349162e821568ab0c33490f334614aade14aadc14aae00de87410286c0f33481381f81381fa13818d0a02b00a02530802530c3345122102115c9e10286a0f334a0ed42c0de84e0c2aad0b019a0b019c0802af0a02550904c908025207e920041c7e06aa4207e91c041c8006a79b041ca3052a74041ca50327420200fc0200ff01048b000b0e000b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x27165d271601269f9527161e271660271613291e6527166e2896192896612715ed269f92252e76252e72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x480d4e41cbec41cb35436560464d7d47f25b45db89464d8535d60545db8741aa47436b1e436b1c44f1fb324e7d436b1b425ada41a93b41a93c403e9641a91241a913403e953f67d03e29733d64bb2dd6113bdbaa2dd60b3bdc061b90873cf3c53bc4d03bc3e43673cd3a5d822dd61339dde338f8242dd60f38f82538f8232dd60d2dd610375e1c2dd60a366cee1bb14335d60c35d61235d60e35d6092dd60e34f70834f7072dd60c2dd609334d27324e97313d34313db72fced430f0fd2fcf232e76cc2dd6082cd4e12cd4e02b05022b05002ac67f2ac67e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x56bc3b56bc41550dbf4c5d204c5dfa4c5b794c5bef540fe335d61a35d6164c5b774c5bed540fde53edd4514fca52f5f6514fc7504d074e45b24fc80c4e45b14d3c304d3c344d41fc39c4a14b545b4c43c14d2ad24d2ad639c4a04b545a4b5eb54c43bf4b53d94b54594b53d84b54584b5eb44b53d735d0ce4a8e04491f8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6bd3606a1ad635d0cd6a1ad7690a68690a6718313e1f4b4118313260cf4e240c1960cf0618313b60cf4260cf6d60cf56685d9d67ddc518313860cee218314560cf3060cf5935d60667ddbd18314260b27a60b42467c47e60b25360b40a67c47460b38e1f28f460b3446696561eebbc3bdba918313c650eb31dd3961eee1b1b908a3bdc051eed653bc3e35bed00585da65becda585e1d183139646258375cb1183146632ced2268a21eeeb71bb14662625835d60a35d6105becee585e1c1831436110456090da5e6cf41837205fe25a5e6cf31837245ddc89596f59585d801837215c39965becd9585d3e18313a596f5b585d7f1837255c39975beced585d3d1831445a82d45a82d0596fad585d1218371f35d0ca35d0cb183723570295570296),
      (36, 0x4d3f616a2d03493ba54d3f6356bc3674862873dd8f5becd8718a366a2d09718a9d4c5bc14d35084924534924554d350a35d6185becec718a1e6a2d0a725336718a984c5bc05bef4870e2f26a1ade6fd8446a2cfc596f556a1adf6dd81f6a2cfd6e69556ddec86c0d446c0d34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x7b88617b88637b86cc7a0a20790f127a093f7b879e7b87a07a0a1f790ec8790eeb7a093d27143f271453792d1978896277afb377afae764dbb764db975c6ec75c6ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x9176d090f6968f7550464f278ef1bf8df710464f2a88d5cf8df70f8950cf8df7118cf55744f1f9324e808ceed1425ae08b480d8b480a8b480883473b83473c8a473f3f67ce3e29603d64b989561b3bdba68956173bdc011b907a3cf3823bc4ce3bc3df3cf3933a5de389561339dd8287782489560d87782387782589560f8155ca375e1b8155cd366cd41bb13488d5d388d5d088d5d288d5d78155d38778228678228155d28155d785cd2c324e9a84480583473d2fcedd30f0f62fcf2a82f70f8155cf80dadf80dae07f851d7e85737dcaa87cc73f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x56aaea56aaf09a9f9a99dda698ed0099de1d98ecda54313988d5ca88d5cd99de1b98ecd454313494ce7e97edd794ce80966ed194ce9894ce9a504e4695675393c73b93c73c94ce4d93c73d92e4bc92e4b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xa762f8a762f7464ed8a670f9464edda670f6a3e759436dda436dd844f1fa324e7e436dd7425adfa4ce6aa5636da4ce94a4ce46a3e753a24aa83f67cf3e296c3d64bc3bdd683bdba83bde493bdc031b907f3cf3af3bc4cf3bc3e13a5e619fed4839de619fde61a1787aa0f87a9e5e61375da6375e1d366d00366cda1bb13935d60d35d61335d60f9fdde38678258678239e5d828678249d4f4b324e989d4f49324e4d2fced830f0f92fcf2782f7109c71bf9b71fa9b71f97f851e2b051d504e944fc808)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x56bc4c56bc52550e094c5d684c5e494c5ba84c5c0354107f35d61b35d6174c5ba64c5c0154107a97edda97edd882f711967557504e6aaee36d4fc80d4fc80a4d3c4c4d3c524d42014c44cfad73af4c43e14d2aea4d2af04c44cead7382ad73934c43dface2f8ace2f7abf6d0aa7696a9f55095675935d0cfa88e09491f9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xb3a96cb3a960b1cf4bb24d2cb1cf49b0c805afe7cfafe7ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x88d5ccb65bc3b80a6ab80aab6e53dfbcad0798ecd398ef43595ab0b809da595ab3b809e76e53de5bf206bb3781bb3785ba2799ba279ab80b25b999f8b999f2b80b18b80b1fb65b1f180fe52253771ef159b750f0b7581cb65b20180fe2b65b21180fed2253911ef1bb88d5ceb65b22180feab65a101ef158b65a11324cac8ceed0b65a122253a11f285f2253a21c08f3b65beeb65b78180fe61c094b1dd2e31a70f51b907d3bdc001ef0913bc3deb65dfab65d20b65befb65b79180fe3b65bf1b65b7a180fee1c094e2253921a6dd01bb1371a6b1288d5d588d5d1b65bf2b65b7b180feb85cd2b324cc459598cb5d986595f1d040d03595aea5959c4180fe4595f1e040d05595aec5959c6180fecb40401b40403595f9a88d0b902007c02007e),
      (16, 0x56b50db80a839aa46056b50f56aae5be1f63bd5d8fb65bc1b80a36b80a9dbcad0998ecd856b438b80a8e49210556b43a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x56c1fe4c4476c1db594c43a14d2ae94d2aef4c4475c3d99ec2e22a4c43a0c1db5b5959a3c3d9a1c3d99fc2e22bc1db5c35d0d06a0c3c6a0c3da88e08491f97c00728c0072cb65b4618108122537c43647843647bb65cd6b65b4718107eb65b4918108922539543647635d607b65b4a181086b65a5dbfe794b65a5e324cabbfe792b65a5f2253b61f28a62253b7630e9db65c02b65ba7181082630eb122537d1ef15a1b90823bdc021ef0923bc3e0b65e49b65d68b65c03b65ba818107fb65c05b65ba918108a630eb32253961a6e1b1bb13c1a6bbc35d60b35d611b65c06b65baa1810879d4f4a324cc3595993595994595f245c113b595af85959db181080595f255c113c595afa5959dd181088b40402b40405595f9d35d0cc5700a95700aa),
      (36, 0x56bf696a0ed2493ba956bf6b56bc47c48d86b65dbeb65bcc6a0ecc6a0ed9bc8ed94c5bcc4d35126a0ed349245d4d351635d619b65bcebc8ec76a0eda725341bc8ed74c5bcb98f1fc595abc6a0ec2595abf6a0ec36e53e25bf207bb519fbb51a2ba4ae54fc80b4d3c4b4d3c51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xc614aac614a8b808e8b808f4c56119c5611ab80af2b80af7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xccc54bc953b1c953b3cbcbc6caca0fc946f4c946f5c87589c745d7c745d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x463dc5ccc57dccc56946323d463dd0d6d2ff463dcaccc575463242463dd4d6d31dd6d2fcb643e01a70921ef302b644cfb643e1d173afb643e31a6d65b644d0b643e45bf3cdd173c52716bd2716c3d6e7a3503daf503db25bf3ccd173b09b73ca5031e85031ea56bf6556bf6656bc44b64476b643a1d45b594d35114d3515b64478b643a3d561fdd45b58503d5a503d5cd35838d24ba2d24ba1d24bc0d24bbf50310e50310fd24bc14fc80e463e021ef3941ef3014632a6463e16d173ad463e0c1ef3b14632aa463e1b5bf3cbd173c3b643c0cede6dd0d1f13a44a1b643c1ced45bb643c3cede6a3a44a3b643c4cedeb0ced4572717112716fa271707cf6eca503d2c503d2fced7d3cd3d46cd3d497da7047da702)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0xdc133adc133bd9933ad99339dc076adc076bdb0037d70009da8009d70007d9876ad98769d80009d70008)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xe00118df8106de0106dd876add876bdd8769)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xf3f374f24e0fe845e0f1f35fe7bd37f064ab1ddf9def5d12e5b71f1defadeecf49e2c6eced853cec83e9eabde9eabde7eabdc0eabd63e7bd36eabd62ebc3caebc3cce5b71cebc3e9eabd34eabe23e98339e98337e3c807e3c806e845e1e6c856e7bd38e6c855e4d0cce4d0cbe5b723e4d0cae3c805e2c6ede18386e18385)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xff08e8ff0af2ff08e2ff0aecff08f4ff0af7fe31e8fe4e94fdc67ffe31e7eabe96eabe94fe31eae3c808fdc67efce756f61c6afbdaabf789bffad355f61c5ef509b6f400a9f40295f9a97cf61c68f9a970f789bef9a97bf61c5cf509b4f400a7f8825ce6c854f61c69e3c804f789c1e6c853f61c5df509b7f400aaf40296)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0134
