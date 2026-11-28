module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0541

private def images : List Nat := [
  0x800447190a64c1283c8a434e3980447190a6440c74d44341231100c8a8ce9a40613e6d444ab100c4929cc4c40613e4d444ab5a46e940ec202440394c341239100c544ce48e640394c341238900c54cce48c119a48c58cef8900c9a8ce48e440322a33923129f3010f14b0128b4483bcab491809b94234242520062b60e8393301067629247026c8184a89180509c6448ab1ba504b0c0991804b942341c460130508d27890a3026c2400c24cce54523218106391258de6940405a48c1acb2740ed4024c8a40438d6e0114c9b91138e517a40438d6c891409b102338125448c43ce399140639023400c54c8e444e38a1427c880336066c8022bd0a9a9828a08033c045320e44ce314113018ab73052440062adcc0184f849056ac0c24c4a49e2f991c062a06120403124a725919246c838ea202691b20e3a88014173018a97300e9ac46495b0149b0018ab725847024a81848239700186d922246024a71848980828198a43d44039933412391a0e1012c22a467a0022c54c999b0008af4280a13632415e70284d8cd0579dd34c40419d8a84d2e0106762a4031102731519412e01067628126444a49de59090a3022c23810335d3415630204f84947696040312e12a6774266201a812a2a908806a0ce911808a9c61200e240464ae4d8ccee53069200023208a6be513424e101692320020a466290f2ac727b53030010748464ada5300449414c725c48018a91848028522310f89e08908c07a88c100c4921cc54404531029b8d0009065120e64c4021a4863a0b64e29010e35ba646022a71848611c09aa061200674142649050284c8111271d8e9a40438d700094881992794403124a83989011808a9c6120040322a33923100869c14c724487c8043c54c0118a120ef9400c248464c5cb0308e1193382c403110a839930184e231109ac023208a6c24f0114c11933740024188c5c1d3341b2008af429845026e408d0039931193159452440062b5cb039901193359650719a82004a5100e9b0d048e445022c408ce921427c080335440418e349239c1c66a080129440323333923038d32311058d8a908807a0d0009483419279408509f0200cd0246c838ea200040315133923,
  0x710138b0cb48dc404d9132d23610137c4cb48dc404d4c341230090471a4a6448a9022c408ce10088339528354404df13312361013544ce48c736c16e2a0c01adb2740a830046041122396d1cd30638ab300c2029e823271308086c88a8bc735c12e2b4c01a572740ad3000a23e71434e32c9ae4406b300735c18e2a0c01180e6c0899ac460391022e6d300448390a64cc2029e823251800c4409cc549802194274112300449b90a64408141c6549a5700828198a44846041a823a4b0184e9b110594061323343965308086c08a93c46039102326b0185063912594061399344165]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21640 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 6, 2, 0, 2, 0, 4, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21641 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 6, 2, 0, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21642 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 6, 2, 0, 2, 0, 4, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21643 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb48e0497418af41b95e0212ccc46599888af01195703a084c460c74201141b831d0604404008808c1101080b27e0164fe00c7e8a4ec394918d290b900c43b8a264b138a9926b9064ba40c18e84925cff23c8e2456114872f1106c781f46343c8ea018e85031d0b1de64c38c89c719140dc3021a86083213a0186e1830dc21022ce311a88269650bc6f50c52582c9358269648a9726149c980c44204e75589c9ec062216242c484694c0811651022c01f1a0c28525050a4309a5aa1f1c74269610727040c525a1b1d642d2398629320639fc0c740c2852484d2d409a5820ea4802d237850a41052f0c134ad02695e84d2b805300e0ea48421310831d070752360c741414c0302237f03414805c9480593e8031f9),
      (96, 0x24bd2e47904492f4a11e410305aa07ab8442d5e485a46d3f599e0c73e418e77125e9a24bd3a497a6092f4a91e412305aa216af202d235831cf23e3cae497a8cf8e8411e40c23c8167ab6dc2d23611e40f23c81a55c0d02d234925ea13a4044497a88c16ff125e9e3c4ec4778b28e90109665ec2ccbdc778ab4b32f59665ed2ae07674808ce581715703938d8ce109874213101b178d362f186fa13818e7a02203f3632766c64e41102302203a363270088104c54339adaf623c93e699eb4cf6390b24c232c33c658714caac88311090622080c441c1888603110d063a0262a17818e7e125d0124ba084974008f23a125cfc23c8e460b56cbd82c97685e0b48e85bb56c18e80031d0424ba104791c08f237157035),
      (96, 0x33d8e04790b4cf636125e56525152a38ab4b330096660333d8ce67b1b4cf63428123737d09e0880ecd8c9b8220420b2ab416556d3cafa2795f6061b8a8c54c914a89a795f5462a620c43cd38aa527154c0621ee9c552d38aa6a715474e2a900c43c538aaa0310ff4e2a9c9c5544188808310f44e2a9e9c55481887c2715504e2aa60c43c9342aba644da4c8812234ced22de9245bd448b7a2916f3d2b084982d584b3f0a1691a818e78a45bdd48b7b69584212b083a4efc80b48d0916f5cc1700a45bd54756bc779414b33229de4a2084c3c55c104ab81f9c6c61084c3e6faccc18e7982233e04468c088cdd190eba294f94529f089b7802130e1b1a6d3634d8874ad10ac03a0d8044052da0c73dc92f4c925e9c),
      (38, 0x469bb2a99915532ae9585d150ccf99ec6333d8c8916c0d2b0b899ec6648b5f667b1954725116665233d8c267b188df59a0223390446828a53d14d62c1b1a6b504d1649794c92f2811e42e33d8dc67b1bd40faa18a8ab24bca84979448f21819ec6933d8d467b1ac92f2b91e42b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21644 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb48f81691e02d23d35aafb3d5b70d5b980c16f905abca4756dacb97b997311b12c9965cc0610989421314b4f03969e074d0c114e3634042626084c546c5fa0d8bf3831d0f0440286c6664d8cca82201036332808805cf8f4d1f1d01665a5e1691f58d82405a47f67556460b7e9733972e672f65cbd8ccb2659730084262c64e05cc6c114e363684262d04501a0c744410ff7021ff2043fd6087fbd89644ab660461e054ad9818d8cbd9b197a60d1f0bf83c58337aafe0f25eace2bd59c9746592e8cb41027be204f595f6f105a47e5d1956afb795746542e66755b29f2b357696ca7a2cd5e157dbc0afb77d6b62c04262b0455b00c74401112f0222630444b28c876566aecac55d457dbbcad9814d8ec89b1d90),
      (96, 0x58aca6ee597918a9a85960d0b2c1eee5991dcb32831111462b58b1577820b30a315aa0b2c161658302cb07059610772ccc105989dcb338416630622200c444918ad6a315ab0b2c2216584ddcb313b96630622288c56bc409d085955c59aca6105978186e3a3153459aca4ee597518a998813d00b2c24b35779dcb30831113462b5ce857d1d0afb398ef6762a8eec5521d4687ad9513742beae63bd4f8e953919c26e0f30e24669c48cdb80f2b701e58df19f1b83cb9f1ece3e3a501691dc2d23cb6a9e7305bf0daa8491d5b7b2e64565cca410989da781f9c6c62084c500c74381110b8222114643b0b1576962aeaa26ddf084c486c7714d8ee221d2bd6c52426c772cf8f2a1f1e9d3e3a08d6abf02d23d9eadb9),
      (81, 0x1f1ecd774c62ee98c9dd30b3ba617774c3cee989ddd30fbba628774c7208884c1110d2c55e1774c566c770d0e95c3ba621363b947c794cf8f4e3ba635774c6cee98cddd31a3ba61a774c36ee9861dd30cb2e5ed774c44ee98b1dd314bba620774c46ee98b5dd3151b17e6774c74088044d8ccc1b19930440307c7a65dd317bba630774c28ee9855972f5bba625774c3aee9899dd31c021fec043fe0f09811e13031b19797a4b84f4970de43c32e8cb11027b2ee98b9746553ba6135b29f0b35755dd30e3ba624774c6e08896c111302cd5d4784c0a6c763c2caae85955e772cbeee5980186e4231536)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21645 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21646 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21647 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x24bd9c497b321d522459b038b37bb1f7d3e3efa891e4228c599c497b562b5c8925ed68ad72a778be4ef0f147df2e2ccbfb22beee43771c7df2f8edc6b134a1e0c97102203e3632786c64e811022c6d21624ba504974908f246c3aa4f8c5a19064dce2cdedc1596082b2c24974b62b5cba8e1e282b33105bb8e0acccc1936404403f0564ee0419b4083378002d71343a220ce1125d2386c8030ea9361b1f44194ac8504b50a096e1005888116d0a14a4142938269630727030c525d064db82852804d2c582b2aa1429301d49104d2b109a5740ea48e0acc7c1935f0446f90564ca0419a4083358002d2ff32f1fe658bfccb27f99681f181df65293eca4a7e8d06fd181df65283eca497c0f304974a892e933d9e37),
      (96, 0x9adc6608885962ae8226ddd363b8c874aea42cc7c8599090b323166f51ad57d4b2d1e90b3372166726b71a456b7e65cbfb2166618964dcd6e3590b33333b8f62693902201390b3346c665a2cde9332d31965a67297ca652f954a5f2e665937297cbe6371eca93dd94be60087fc64f21f49e43f3632f9250cda4a19bc9433a978aaf2791524f22ac94332928667134b3d7465e0813e6965a64ba32d652f922d94ff59aba1297c995f6eeca93d494be4e08898966ae7c9e43d363b25250cd24a19ac9433848b8829171021d524a45c484ac27f18b33522e21456b9a3bca6a59993a457dd476e338325c2088cf4111a2a294ff8fbe4c6c69b90e958b629233634e51336f492f66925ecb23c8470ea90a3167dc19328),
      (4, 0x8b3882daa7922b5bfb2e64e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21648 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 2, 0, 2, 0, 4, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21649 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 2, 0, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21650 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 6, 2, 0, 2, 0, 4, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (78, 0x2841d75105d6a20baf441762882ecd105daa107e5420fce841fa5083f8a107f344176e882ee5105dda107eb44177a841fb5105dfa107ef3610b26c216cd84309b08633610ca70126ce024e9c04a1380946701294e00659b084b36109a6c214cd842a9b085738092e701264e024fa10fae9c556288930d11262a224c744499288932d08839a110754220ee8c93c271559a1107f42210288933511267a224d14220f288934d0883da224d54220fa80aaacd8d4d9b1a9d3635426c6a8cd8d529f95a33c29667852a4d8d499b1a97363532744074d842f9c04a93610a26c6a7cd8d4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21651 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 2, 0, 4, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21652 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 4, 4, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21653 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21654 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21655 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21656 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21657 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21658 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21659 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 3, 2, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21660 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21661 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 3, 2, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21662 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 2, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21663 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 3, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21664 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 3, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21665 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21666 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 4, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21667 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 4, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21668 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 3, 2, 0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21669 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 3, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21670 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 3, 2, 0, 4, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21671 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 2, 0, 4, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21672 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 1, 0, 3, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21673 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 1, 0, 3, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21674 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 3, 2, 0, 4, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21675 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 3, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21676 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 3, 2, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21677 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 0, 4, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21678 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21679 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 3, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0541
