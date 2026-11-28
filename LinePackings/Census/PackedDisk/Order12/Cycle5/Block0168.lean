module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0168

private def images : List Nat := [
  0x2380a9b2c8a44e3b566e5c0c40090d801d511a49bacad0088e41a13b556d01a0e1008b6267400894419d1b4d6d9d4715a6ef610062014e408d3856ed0104c819d4b4d2b000696ae7171006000715a66f610062014c408d174eb72280c952ce8a46740a50200cd72eb6100d05111595daf9a4715d6cf61006024715d66f6100600948200cf836b300910200cd72eb3100ca71192a5e29100c861152a5df16100ea2ad09a4671008871a12b55ab0100c92a8e8a46700046611d0a4d6910090619d2b55692019640953a44ef008cea289664d3103882ac0c895dab101548191693cad75a004b0825526790a90200cd72d372280ea59909a4675005471192b44e91011271a14bb4ab000d0611d2aac690089471992b452b201829b8c885aab20186a285044aef000829b8c8855ab2018a81854449f72300ea2ad09a4672300a9bac8a44e32018e408d3855770008e408d38556d008c861152a5df10088871a12b55ab008869220eb556d059d511a09595b2980828b148a5de705a55229ed38d3105e8f1224769570a00828b14895de705a932322b48cef3004e9220cb5565118105111595daf000828b148955e7008c49b98aa5e290104c9214ea5e270104a71992a5e290105533a6d5a636002607a8866452301055442eb69df2001e08a88664d23a3ee08a88664d2395ea07a88664523a5de08a88664d231009533acd9ad31200573328f8a573308178224f695753081672215695731181773271495750114f122476deb00009511a095b5f2008d72224b6be3404aa07a8866452300093119c9aadb0008d52220bbb5f230817442af69573118176522f49573100d122a897b6f2acac07a8866452361017a2a2f38d33008d722a8d7c53300915232cb9c4ef51017a49ed38d31bcaa07a886645230101562a2f38d3301015549ed38d3130817742ad595331181583ae9595b21181375aa9595b07d2e08a88664d2311011552e979db2008d522a4dbbd31b51e08a88664d2310093442cbab4ef051e08a88664d231181743a71595b53081663a75595311101742a5179db512016819d3595b5008973322f4ae74010565221369df5008d32322b4bef40008f122476aeb022816a323348cefb56407a886645239a476ac58a200ce024749c58a200ce51016a323348cef056407a886645237de808a88664d23a5e407a88664523bd6407a886645232014f122476deb001153119c9addb061015b3a6b48cf1008d322ac98bdb400091122877b57203e808a88664d23b3e808a88664d23bbe808a88664d23010145323348cef008973328f8a573002407a88664523000132322b48cef000007a88664523,
  0x12ad1011874ceae12993011c74d6f058d36acdcc200d058e76aa5cc200d089d35bcd8e2004a58d33bd5cc200d0132d3011c74aeb0801567119499c69131d5012074aef222a91009077b6f29a98440810352ef03ad32312b19e348d1444080e34aed122cf011478ceac12151011879d6ee48e349d98a200ceb2810611d2aa46712ad1011879a6ae02ad112287795b212993011c7aa6f08d9409b0867552333a8c1008954af0341cc10089552f248e36acd8a200ce011d511a09badb2201965523348cef33a8c10089546f203ad511a09595b2322cf009458ceac00a5722a8d79d3101a1723aad58d331220e200cb6567648e765d5cc200d099d358d98e2004a13148200cf85eb398d365d5cc200d0a8d335ddcc200d012910200cd75eb3b0e344cd8a200ceb8e344cd8a200ce98e364d58a200ce3220e1008b656761410a3008f65a759d5c04b08255a2771a0c100895567671acc1008954e3441acf009458ceaca8e765a5cc200d0a9d378cd8e2004a019cc1008954e3400e745a5cc200d001d358cd8e2004ab01d52326b48cf100d335d5cc200d004dc04b0825522700e344cd8a200ce009547119789d33201568399499c69342482004d53ef520154732d289c69a59c04b08254a27008d0611d7aad3313148200d193ef554a844080e342ed2398a30053446f5040c27118aa5e6912a8c30091726771228a3008f64677201d65327548cf19d9c04b08255227a2ad100907795b2b01d45119348cf1942eb01a83695e8702165119548cf30088e91a16aa56d0468a7a04401a4db51c04b08254a2781ace1008b62674058829b8c8855ab2400aab988b4ce392ef06d0c40090f0408a91856451eda46ca7a04401a4d0304671212b55690188c40955b4e2f201523090f836f52018a3091193ef540a8a3008f64677201543091193db70105262a90bbce912a88200cf836f30114c408d174eb7aac696de7171006100c822a8dbbe33008cc41155b4e2f6100e552d09a467008d641153a45ed5090c3009174eb781a4e1008b626b601844941ccb552b4ac736d6d17100671010532d2aa4679c4e97deab610025009630913a45ed0090a3008f646750100e532909a46712250200cd72eb6010d05091595daf008ce51195b4d31b4dc04b08255227008d651193a452f12912200cf836f502890408d595daf800d223acdaac6950acc3009174d35b01543091193cada3e362b50a100d2756004b08255a67]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xc0cf40c0d55051d7c051d7e051d5a061e600a1b2c061db40b8bc2061e560a1b2b090bc00800bc070169051d75051d56051d55061e5f061db2061e55061db3051d570400f803876c02000c010005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x1516b6061da1061dba061da2051d8c051d66061db9061da0051d87051d88051d63051d641516eb0e16c70e170b0e16c80d16960d1671051d8a051d86051d621416930f1d921108d00f1d96110ae8061db8130f83051d60061e63061db7061e5807016d1200af0e17091109c50e16c50e16c60d169b0d16750d16a0110b0810011a0400770f1d910f1d930f1d690f1d95051d81051d5d051d5b061e62061db5061e57061db6051d5f0d169a0d16990d169d0d16740d16730d16770d169f0e170a0d1670)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x1a996b061b3c051b23061b3b051b1d051b1e0e135b0e135c199246051b21051b1c1892450f1b260f1b2a0701440e135a0e13591712520d13311000d80f1b250f1b270f1b29051b190d132c0d132b0d132d0d13300c0d5a051b15051b1716009a051b10020005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x231d89231d8b231d65231d85231d612e16922e16942e166f231d83231d7f231d5c2e1691231d8e231d90231d672d8ebc2a89c8231d942c9987201e610b982e2b19721e016c1e016a2916972916722a8ae92a88d22a8b0a29169e2880a6278078231d79231d7b231d7d231d7a2609e6231d59231d58259a7d2492b0231d77231d732212b2219243201e5e0b98331f98dc1e016b1e01681d92061c05f21b1337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0xb8b8d3d1d843d1d803d1d823d1d5e3f1d8d3f1d8f3f1d682a96b72a96ec3e16953e16983e169c3e16763d1d783d1d743d1d763c12473b933c3a1983231b22231b20231b1f231b1b39123c2e13292e132a3889b3231b1a231b182e1328231b24370d3f231b282d9ada3680b9358a8d29132f29132e3400d7231b13231b16231b14231b12231b11231b0f33809332862b1b07673112073085f32780f92f0664)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x431340419361430770400011420004418797400010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x45199744996c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 12 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x4f9d5a4ec7324d93284c1d574bc6804a132d49bc05488df747836b468da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x5a4b1359ca7059ca7f5803ad574d93574dc3564dc755cf2f54cdc45383ca52bc0251196d509996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x73166e7496197496617315ed722e726bcae6702e7c718a72702e7d6f02556e04c96d02526d02af6ce91c6a1c806ba79b6a1ca56927426800ff67048b660b0b6575f85f4e0964539d635adc5ed4ee6254ed6254bf5ed4c061d5d6603a305f4e365ed4d45d0f565c04e15b8786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x5a4b1259ca1b793a3278ce2f77ccbc76003a750028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x9f0ec89f0eeba0093da00a1f7314539f2d199eafae9d4db99cc6ed8fecec962d0a9b53368fef48865bc09a8a9880d6189a8a1e916f55961adf98d81f962cfd99695598dec8970d3480d0cd961ad7950a6794ddbd70314280d60694c4748fecee8e5e1c70314380d60a80d610936cf370372492dc89916f5b8e5d7f7037259039978feced8e5d3d7031448d82d080d0ca80d0cb7037238c0296865b77865bed8b0fde80d61a80d6168af5f6894fc788c80c8745b184545a845eb58643bf85c4a08453d8845458845eb480d0ce83db875f4d8580d605635ada823e957dd60e81f7087dd60981f7077dd60c80d60c80d61280d60e80d6097fcf237e76cc7dd6087cd4e07b05007ac67e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0xbde4b9bcde1bbbecd48b313461d5ca61d5cdbace80b86ed1bace9ab9c73bb9c73cb9c73d865ba6865c018b107a80d61b80d617a3f711b8755788c80d88c80ab77382b773938643df8644ceb6f6d0b57696b4f55080d0cfb3e7ceb2a960b14d2cb0c805af770f5f4f2a61d5cf635ae0ae473fac55d3adf822ac55d7a57822ac55d261d5d361d5d061d5d261d5d77fcf2aa3f70fac55cfabdae0aa8573a9c73fa870f65f4edd635adfa74aa8a6dde3a57825a57824a57823a45d8280d60d80d61380d60f7fcf27a3f710a271bfa171f97b051d88c808)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0xdf2130df2132e01e6fde2f09de28d7ddbe89df212cdf212ede2f0ade28d8b0c7a8ddbe8bdc143adc1431b0c7aedb2110dabcecd9f3cfd763b8d8c69cd763bad8c69db0c7bcd768d8b0c7b1d04b58d04bfdd60b2ad04d3dd04e9dd56ef8d56cbad4ef5888c7b488c7b2cd3960d3678cd367d5d02a76d031f7d268c0d268bfd1697480d0c4cf2cb5cf2cb3d02918cf2cb4ce2c9ece2c9dcc6edbcd36e9cc69b8cd309dcbaa5ecc6926cac840cbae80cba869cac83ec83eb5c83eb0c944dfc8420ba74aaaa6dde4c5efcec66d3cc5f04aa45d8380d5e680d5e380d5e580d5e47fcf28c5efd0c66d3ac7f505c67017c5f04bc402e3c30518c2852e88c7abbf837fbf837dc11b17c11b27c004e5bf8380be0291be0292)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xe88d65e79163e79182e7915fe7917ee7ba8ce7ba85e62d30e62d31e4d183e2e08de2e09de55e13e2e09ae4b75ce3414ee34199e34150e3419be2f054e16681)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xf5cf7ef258cbf4de92f258ccf4de90f053eff353bbe60f08e60f09f1f23bf258a0f1f20ab0c74fb0c759f053e8b0c74bdc08e1dc08d7eff537edf562edf563e55e14e16689efeda7eede0eedf4a4eedda2e1668bedf57ce16683ec770eebf826ebf827b0c751b0c75bea474dea4751ea475bb0c752b0c75ce9f70eb0c74d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0168
