module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0450

private def images : List Nat := [
  0x13293010cb7410eaa6646022a11848954043454c700ce9080861150100cc4125153ea2011883426e5d440339449d589880488180e51193030808c92672c620114e3468c4cc00121847c947880467110aa41b292880ac1e2434f45101283c4869c0674c022410a64cd0a80447a14c999d5008904298230090755899ac40331449452facd94891407a0464b0809d22253cee656645022811a556ae0e32480140cda880871152951f14284c200d1011461324875400228c2735109b293891407a0467c902a2a20230ee342a0112485300a202507890d3c2481514f0118701152120d5839915101493c4869c002304644d6e808066208e92a150008a3099043a661009043952ab6149adcc32480140cea0808611525008c119157424c0114613a48854c2011c89aa156b004518507a25511804732a98cd70955e850984018440190a8325578806620907aa55118047326aa452230093645547a6802304644dd053e546a2022acc080912301ca232a6408109548a7b5f2ab5101156604554991804b8c211006a2a2c9a5e2718149448c4ae66750022410a630045184e92214110065326eaa6264080e8548a93650ab50e1156604848800c4ab98a6526b740c540812011423228c7414023046451d0946935b1c62a040130c0a3e644c566200536550a7c6a244080538cc93e15991406a0467d64d440455980f956245012c308c4009cca21519be756a2022acc09560d4384559813855e45012c30992aadd03150204e155b1c62a04011006a2a6e62632740d562c0448c46012b09b1c95c8488100c599d412a55010d14b1cc71013a24d058e548a48c02dc610954980864b1d08b0809d12672c62856603112e62a4023102838cba894891810611d5652692380b8184022a46139a88514023902940cdac984046893396350912201cd34280119ca24a086d6349a48c02dc6100488100c599d233a7500890429915101593c4869c4eacc062458a4094890086a31d012215010d2531c683aa0112485305044806255cc5314405251121e713a15018936254012204029c66484401a4aab1317bc045205261a1578912201503329265570719240094244880640cea48488100a719941180483aa964d6a01188149c68564022902830cea8880321527329130804742aa449ac95224501e81184601110931d55800452050619d311006822ac549e6100937554883632abc8a03502308c0255d353229,
  0x262750062458a4008caa050599d20119440a0e32e640091463e4a3c44885080538cc9090fa900a819920115240a0c33aa684ea0111e8530046544642dd0909109180e5119533a741010c22a0810092a3d513b40464c46455d05008a908c8a31d001194119135ba0022a461320875240228c273510a5004608c89add09008a3099043a864080d9548a8bcc400a2aaa24d789c602eb323229130c0a49c454522618149448a7a44b302758918f481c614e8b441a59b2a92380b8184c7552480172308c012184a494f8cccea0808611501180483aac9a56610090455527b5a2448c08288ea80c2441b579573a8048611f251e32011823228e5c004656698ac677a58404eb1129e78b8809d5266ac6023222520efa4a20228c27490da880662090929f5100ce512896464644aa01122a63a42012887aa276b80451850921b580954301cc226740090c23e4a3c629202b37894d399d5980828b148]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 5, 3, 1, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 6, 5, 3, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 6, 5, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 5, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x259a8492cd42892d648436b9f23bb920f9ae7c881a64436ba1202f148f9459c70022e3d0d321db3cc0e00d0c6a5c423728731a97100d4b87c6424c6294adc189ec18bc3e785a7e962a3f0314a56b8a52b6852959c2620c40d210d09001f02a31602220b20d1b7b8844fe83432321e13fa0f0a9a87853182a6dc22114881089fb05463f03c28bc1a36da0d0c790784fdc3c29121e14c30d1b6906863a03c28b60229e10d1b7086863f03c27ec1e14880d1b65868637c42299a2114ca108a63084519c4228c821145e0f0abf08457543c2a661c57a00d21cd86874a8302256181240061ecc830f624187b1c151cd90b90620312b382a84341312740988ee04c47682623b60c4adc081ec1838fd2c1895b40c4ad7059f8182401f00c1f3c042873011710808b87c045c40011263),
      (79, 0x54626c4227021536960f0a6687857542a6db42114891089fb85463c8422afc1e1467108a9985586c42a84ce5817d52f2fb2160d4283024e85d57a00aa1cd84c4900262256151d2a0c08ed854622c2a6d1c1e14ca0a9b6905463a03c28c81561aa23b5df05509682a38c41561612d9ecc8a4f624527b32293d8e0d0e6c884530c4228b65817d62c0bea05585e82ac2de5b5d262c1a85960d4243023b81811da0d0c4d868622c3431601a36960d1b4715c82c83c27023529e10d30d8869099ca8d77c1a61aa0d212d0687188a6bc523e6ba121a8b386985e834c2de515f640d30b09399e6098ba4c4c3d99258beb12c5f50962faa4b350b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 5, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 3, 0, 5, 3, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (65, 0x5817d70986a59d4bdacb06a18720fa60987d48604778b02fa6702797370bf98844d84da1a901e14e70f0b450785988422b4421154a0f0adc07853303c2ba86834ec108a3c8844f902a31da21156e0f0a330845490d02f34681799370be61b43470da1a8c1812ab0c093a9accb14d069c4131223098878854747c3023ba2114aa330b5419428783c29c86320cb108a3d0844f942a323021156f108ad18784fe4422a4a21154b0f0ac0078522c3c298a611f90108a3c0844f8c2a31f41e145d108a5808452bc422956211599)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 7, 5, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 7, 5, 3, 0, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 7, 5, 3, 0, 5, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x2508c312846309217ec459d17a2cb2d93634fc9b3a0845965ba2cb2ccfa17407b1ab83e85ab220a619246a3698184a459503a5c8da52846c0942367490bd82485f0522316c8e0be1469a5ea2caa4516551e7b1ad14415a7a186e0508425e842132410b532006de8ee3e4a771f283b8fa31fc8194fe40c67d0bbe3d8d9f1ec6b08f23ecc771f41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5614d6ab0e775b063f0df2c9a5614c5b1532bd58738caf1b79578d8bab0a625b084feac39c40114b82a104c5b0995edd3c8b6d0fb1b60c7dd58531e293c8b561ce39ec6cd958531c293c843e85d835e06f1af037ad0494964190d320c835a8a05cc5433a28afaeb4a0255a09290c842b5642150b3d46e5909982ac209d56104dab08285584114cc1f7f561043a80249d94036229484d561107319213d8c90a09723ad6419032b088358c909cc5433b1a906aaf4836d7a41b43520d41a9069af48365860320c0481f561108b01208180903cbe0f10561101af48231584750bb00ff5c04702b088096c031aa71fb15a13582b0adc164ab22b03f74561d0babc6d9d544a9eac2b6b529c21a9c80454e3f1aaa254a541891a9c81554a6f989f0c665106682802be93e23fc9d0b9f),
      (6, 0x1c27b08a841446f964cab0a6b95873bc7b1ac1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4b9f3b151aa05607f289739d7872df2a5cf9d4a8d77ac54398871e54439700d2e6bf4546e882a3743b5e0fc9af07e6b03f9386c21ab5e118daf08cac5439928afaf1397dc1607f244e626d27313713989b09ccf2f0d82fc6bc23235e11998a6db0515f3027313a13989d49cc4e44e679b851a10428d08a1079cf083ce5841e7441df7120efb864e5f8082934ac149a660a4d2f03552581aa9240d548c6424c30084177fc3d1bf214c9f90a66fb1094272c1b144fc249cb0c0f8038c7b081d3d56899e4b618405e254b9afc951dc9880bc46f10336770301bb4337dd604c4352e015e9705af4b8286a5c00352dff5e97048d4b8146a5c08bd2e0c19092f300debd806f5cc037b0601bd6af83bec5e1942e90ea77393b3b00dec9ce4eccc037b1601bd9b949df18604eee30246),
      (72, 0x84250731509910073ee535e2791a81a151ba2640d5e8da201a14a503b1509898a9948c5426329af141399e597a5351083c7d841e3d2f4a63c9cbf024e62775e94d747c9ae23e4d6a5720658e9c9631523b0a8ee4a405e241db3ccc6954f052941abd299b62a1132f4a6adaf0422d782126824b046608c1af0448d7822562a1931457d722cd26cd0495f8b34cac59a6522cd3271467b44b920ca5c905d2e483108487a89242342121ddec189ef101f51a911e2f489097a448235223b1a911d2f4890180906e97248f60241c30120d97c1e04bd220388060e8a52251860386546a82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x1c27b36a841476f965d9ec6ad0fa1668ac29b2561cf04a0df6150625e9735616f954d1ec6b35585764e13d9a97bc4b2a104ce564c28c531b26f965d1ec6aa958532e293c85561ce4ac0ede6565624a8311d96bd9fc9d15b2567428c532a795958b2b0ad8d807040c0381f581dbd4a0df6a506fb32764354b9ab225cd58a485690292e76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x97231a45950425c8daa8440d08b2a09a08b52cf87da92842a494216e4b9ab1cf12cce76513a9427ab3e85ad22c974e60360b301b069a855f4e467726a11e7370bf59a847f4cc5ae6662d5b301b04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 5, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 5, 3, 0, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x4420bd1a91345242aa2883f16372a0da891d011087b08840e0372a0ca20fbad448c146e53f551235a1b954cd54b952a63619513924a71bef110a546985b554c2df2a619b38dca94a921586e72787221059d2c6a09ce3f323520eba485b8d242aba8e2d4f441f85)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 5, 3, 0, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 5, 3, 0, 5, 3, 1, 0, 1] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x2ae12b95812ffab84d2d5c25f6b41ced5a0e34b092fd5845c1eae1b21570d12af8bced749aceb41f45570f3aab87605683526ae12cf581331ac098955c26deae13275812e4ac097ed5c26aaae1305570da7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 3, 0, 5, 3, 1, 0, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 5, 3, 1, 0, 1] 8 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5882e42c41719620b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 1, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 1, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 5, 3, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 5, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 5, 3, 1, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0450
