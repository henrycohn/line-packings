module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0171

private def images : List Nat := [
  0x904332919adc40094664533ab84890144652277ce91628803090f011825225579e240098674d355c00450a48855a77d20f6c9023008a855ed9204601140120c464a357aa557b608118045008c509127d60604ded820460115283db4408c022ab37b6081180450046411527d62c6008271a0baa66040a4453cf1a3000110cc8a66b70806239106d5733004473269aae000104c339734c4061388c9a63450144909106d5c60184e652698a88030a6ca452f512824014464e277c255118045312e0114e11a13ab50294100229f4618023118aa466970184708d05d64802054229e78cd91acd8a200c243c440291489ded949f16d1023008a009005119389de220112a3ced5c28d93c4889d44000c27288c4ce3401142619d59a626009d28552b2b5959b944018488a804151126bcf1008c4a2a4d7a6201188c551f14ceb38b14401848780c2711954ce2a11812451a57c5549c58a200c243c4032212abda558271628803090f201521220dab8d0a3db2408c0228045304674e904564f6c1023008a049ed820460114001142441b3718046384682eb24562f6c9023008a0104663aa99c54403142449f5818041218a89e757464f6d1023008a2018e11a0bac9002090aa3cf19b0107b6481180450004608ce5ce0800046232698bd528bdb4408c0228117b64811804500024114f3c66c001ed8204601140208ca64d317d0008b14401848780006bd023008a3004e442b3595a40284c33ab34c404128cca4669700020208a8bced510121220dab8d49c56f61840224061308a93eb040080509106cdc63081063aab9a4805118233a74820061308a946af408c0722156c9443080e6526b8a4928d58a200c243c0450986752698d5736c5c610089acd716b8c0120a01188c54ab14ba558a984008ce48080509107cda60464c51006121e20190e8564d2ae748adec308044900a608ce9d2080104653251abd0000082439b15980002dec308044d2337ad8600905000825221369de01188c54aaf4c48050986752698ce917ad86009050104a332558a5c00004443a2d3aa64030c242a1570a8c019d38a4aba4e234bd8b30080309c822992ac004030c242a13738806184854ab00444e30088549801300674e292ae33138c02215464e227180442a8c9b8503008855193a44697b1660108054902331d4800829214c33a910004e300885418e98a060110aa3291138c0221526008e122159b4ea,
  0x6100e552678a040120c4652717a84021912ab5f1552714b0803094f0284c011c99c0c09b8ec8a902010003104a945ed4008062a513bd02a466763d481008011904551f19b0440310a89df5900c08090d2be4a00808341a55cdc01190c229f19d0c01120eaa56d90004328486be323004a711899d600119c4441b59280c238d0aae48130041515179d331100c552277c90242a40341b5710023508a8bd3360046511938a6ae0114e11a156c90e20190aa46b91984051d348d7030a504008a7d5864d5c382e4d300809a58e2004682c10918402314f418404424d2aeae30810755654cd8230208934afa28524400672eac208805224f3b6b04ce8372e0d300800104c545e74ce558344879d440184093a0b2a6ac9c683625cb300802304e342ab4cc040304a89df244eb14b0803094f0466961006129e000940231317181199d8f52040256713b1ea4080400048019cb8b080044ec7a9020110292804646ae3100c71a155c90212a8801a0d9b8802298233a75822934b1c4008d05b0807526919e2a5090c011d3ac0ca01282449ed819c40419548cf3500c2241d54adb201a0412a937b500121402323371800248488356e3000471a135b50284aa61008c53d0a151802393381aac98dc982cc02004a6008e4ce062300ea4d233c542020c4652717a80461942449f1a0806811126be8a4d66372e0d300804cc6e5c1a601002520068366e20048800ce5cd84100c822a8f8cd8201106855ab9b8001188e9ad31600807326919e2a9d12372e0d30093a446c4b9660100e20a0693569ac052700cc4d5449d623625cb3008000944644e99b8043304aa45f2400091b9706980400223625cb30084030ca1224f8d0128344879d440100c518487cab00088a3224f6d600110ca449af8d01388d8972cc020806221548bdb200888342ad5cdc0110c88556d7c8c20408eaad33600c26208a8beb20100a3090f6ce000010253cec200000300451de81184071193aa62a1180e222156c9402018233a6b82002311cc9c52ba8082519938a6ae0022a6100233920001ed40806594c2021d0aae6c20144608ce9d60830812742ab4b080309845522f920061508a93db0408c0822556bd44ac66a61002339201194e23269ac1440504893db0332755388011a09acd837260b300801188e656695c2919a984008ce4823353080119c9100c8951af2ae040298233a75820041194ca4e2f400024008a7c586,
  0x41494879e3460002700cc4c544200cc12a4fac106011c2441b592840220ceaae716008e1315389d359d52c7100234164009c68556d9210254806836ae21804809126be8a1009033aab4cd8c2026aa44ef4080460a8a8bce99c0c09090d2be8a2004c33a695d60c20282544ef9204a4300474eb033004328487c674]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (31, 0x1815a00883db8210c4307c7cdc1c0a4506800941f1f2e0702ce81a00a4060567c0512da00c3308130cda05c018c0512bb0540150130cdb0144af00512ba0144b5c110cd60144b640512d803c4ae40d1f2802c480c08150901e44740512db00c333c010932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (7, 0x301f490bc02802d0b360a84808281f4609c3998259116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x33910c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (31, 0x5e10b81747d245a0b36160028056229212520f046483e11920f455108e138870c4d399f134e680520e321445a984e21c6134e67849483d128423849483e11920f0450e32108e6784239a0108e67c40038b0fc0ee83c16a60ec7d183912020d83998349116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (7, 0x674b420bc02882d0b381904818642c9918c52a860911f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x68910e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (46, 0x21074809610f225848909034a3218d11c962cba258ad507d3460250d3209310e9240d2888e03362300ab8743a9e22c75188b158f220e9fc743a9d1d0ea7c861e5c1c80f388616740e4b2cc39121b21056148432c61ba4560392b4d20c7bac803a981fccb807d16591f45a107a03391e40ac07602df1d0ea58743a971c80f1c6c12a51c40ca06e91531ba455c6e91561b0b6586b915d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (96, 0x2f51c80ca44282f51c8cb850572e14174b8505c2e14178c11d3127504e49d413f27505009d413532505109d414a2e14158b8505b31d2908a3446c27504e89d4141275052c9d413e3144dd4b850582b845fcb850592e14168c3145728d11ac9d412e27504bc99044a264113c9a17ec2641140ad4e602e14130b8504b2e14134c143a227504e09d413b27504f09d4132275050c9d414927505309d41452750534ab521c2a515b8bd471f2fccdc0bd47222e91c64b850482b846c4b850492e14128b601792944700a3446a27504b09d412d264112499044d26411389a1aaf2d059d0ad4c942cd42d0b350b22c13250ab50b72b84750ad4ef92ad42ecab50bd2ad430cab50c22ad4300a9452529c2d48a511c828cdd189d367c274d9e89d367b274d9f49d367e280796499037127c7c709d367f2686ac0990373),
      (8, 0x27504f49d4133340ac349d414427505189d41473385fb0cc16a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (54, 0x2b8b070ae2bee3b8d304ff281d3f4a3fcf310d83dc7464f9412a3e504c0fa1cc73e504d0f941423e50520f312323cc4424f71d223d5030cf530563cc4428f034c7340b274ea34a13a8d280ce1aaf200ea70ee34c3384a998ee34c224cb26cec2a553a8d298ea34a73a0caf87a033c1e80cf4e603351e80cece603343980cccd72d72304cb2ce434d2348b3bce2349e3846a2cde33a6374cba4d402d21e80ce0db02893602d48d7290c3500b50d21b6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (35, 0x5e110a4892d085a0b3816002891e4ef944142f51050bb44142dd2111d447932510a367c428d9ed0a367a47047211a0b524646ac10a367f458dd191050c0455325112452544143091050c343d42c90f50b443479650a367e428d9f50803714200dcd061f1c414b26505120640852a901911f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (7, 0x130290c4bc2d492d02d44ac6db1292d9649a457525910e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (7, 0x13a4bf34e06ac13605b94ac6db52930704d6444932910e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (39, 0x176843d414ade9052bb95d0bc847f43b759d800d7361885c447216f864e5b420c96a08495a0110d43037159cfff9643fe25802099620823580209d5f85b7574d9ed5d367a569e2b55815dc55cdd195508235497c6d51919c53e45754d618253586154b0373521860948618551a12cd4584b350c0dcd404bc64f8bec93d2fb2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (35, 0x841d42210752c96113025847519b62b32110ec48443b72118a98962bb966586159065c6659c2ed95113065444299065ca64a16dd9065cf64197558f77d363ddd757b50b763135f98a7a0f625dfed867228614110d8202d460416e57e367f22c752d7d70bb5ed42f57b50bb569e2ad790849)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (31, 0x841d4825843cc9612252110ed0962cbb258ad547d3070659c2e99510f36a5f8808c02b222c75208b15905f5c2e9a707ba414b2ed05122521056408432e169645f9052b551fd0ed07f32e16881ee87902b21d80c11a07e201c40c119e917e672465c6c3070)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (49, 0xd02b7a76d8609d9843d75a12cdd477d330475090f50c0349800dd3290c7452fcdcb629d735e2adcf4d7e73d1495cb62a1735e2b5cb62a67245771154ef96b18a75c78ce243d43090f50c364a1855c408327080dcdc077fb3050ec5b01e59348fff9be1b6c6f86db5bd4bc66e98accdd2f216e0bec9af367c6b18a85b786156bcd9f9af367d6de1849b508266ccd9fdb01f1c6bcd9fdac62a63058a99aa0827)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (60, 0x879645a0c6194875645a1a28c83f4a3220b65c6865e83e16864e85612ce12775d8318622115f1b838b65a0e3070831860a0c618582d97560b65ca825c8a2073fe281cbeca0465cf80ddcacd02c9e70136ddc04bf33386ac2018850751dcaded2cf07fa2141952c9e7f0cba9fb67a37e5f8ece832cd7dc1ce1f4086d7c81d0d6a07387c016d1f005b978d36dcc132cd7b9f8ecd22cf07b4e8f9ed1b6d7a99e8cdd32ea78416d1e907437981341e51ab078d2fcde105b93486db5df4b421e40289dd0b38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] 6 14 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (4, 0x2584818962c9988c52aa20911f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0171
