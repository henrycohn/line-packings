module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1591

private def images : List Nat := [
  0x142ae018899b156b28808b268119d51008a822eca49e7028808b268119d51228a010d1b31d301154120cfbca0d14af00188bab9893008c83aaab4d230091222990b51e71008a44a0cb51e762880b3a6811a15038c26129042a571490a30214611d602880a3228119d3702961190c9416555080b3228119d312ad3010d14b1d5a2880b3228119d3b3142a222401a4f8bcf3a59434b080b50048aa6673123012ce119135c1b5bc8047d22662923b4004ac9e662923aac69b4dc78b080bd0048aa6673123bc804a2a267312382c69b55c79b08000af12298f3cd35202d164d3479c6bbd62c010477a9127560620192409562015465a687c4e3122ca30213611d5b50808b268119cba59428a1e401a4d43e7612807ab0902020e65532bac6765636010477a912a3636120079a88e33af00088d921542014c83aa8b4ce30128e11913b416d2014c75a68a44e32015465a2893ce3bd5f2120078a88c45236128079b08ebc004ab9225326701292120cfbb60bb4542a21e401a4d009d523150ba6675dc69855c79b08033a120088da21561010d34a0f2aef59a480abaea11a0da2236128079b08e50af3010d14b1d5b3142201d241a1533a540088db215133af20088da2151342880088fb299364d42201d441a1750acc010d34ba15754049d922532273028f1214d2c6d385c04ab92253267010d075a686d563639422021441a57009d53424c4dd650408a30a4cb228f5c069bd5c79b0801490a30216611d57c8f1a59434b0804b9748488db18020404a231c8a5a670415630a4ca21e554c04b32a683923602a923a071aef214aca30214611c9802ed3484b2bd1472480ac2ea11a4d0544a71268b322750ad3010d14b1d5902ad120cf2ae1670a76018898b15480aae018899b156658809baa811a0bb51428a1e401a4d0104a73268a5a270104a65a28951e7bc9f4120078a88ca49f6120078a88c1011271aeaa41a5030809baa811a0b049f4120078a88c40a54010cfb299120256120cdac1cb20292120cdbc1cb40a8a010d1b31d320154120cfbca0d12a4820197819d5122502015771995012cc40a5471a0ba4880b3228119cb1011222990b51e7102122214eb51a7011c650a968224d038c2612d242a9145942a49e401a0d0398430a14522571228a30216611d395102bc1a4019cba5942921e401a0d95a06a21a40094f84804bb922532a774004ad9225326781af20088da214f45142bc9e401a0d80a560188bab989019c440a5662a9165080b3a6811a0b03080a3a6811a0b04880a3228119cb00a500188bab9890104663aa8942eb1014834a0cb51e50088c33a0aa5a6905142921e401a0d,
  0x118a120cfa4a170284c010c9aba1204d87a45457a040000c4129116524f009480188d941d50100c550477c9100308e1190bbc254121520188dac1d6008c82298f952d11100c42a477d2d002052229878d2ce01810121457ca8c00808341c55ce8c100c4822cf54aad3004483a4965aab0008650a8d8224f0184e231498da9220152120cdac1d601052521878d2ce0004e018898b152159480188d941d5308088488da59cb118125208fbd1910288c11913b3a15308127408bad98970086b418895563118085508f959910184c22911b524f018542290fbca0d118104488dbd14f3004e8590ca4d651100a448cfa5a0d100ca9220cb51e5008ca71214b3269300504494eb55a50114e11915b424d01012120cdac1cb100ca44a0ca5de551014120cfbca0d0204a010d1a31d3100904494eb55a70100a120cfa4a0d100c8849caa5da52014c11913b3a15010465311375a9100048010cf929910104c42a4eb5227000c80088f92991000500188b9b9890104a331d2a5a290000222990449e700006101116114fa09480188d941d67008281aac522573080a921e4652f13004483aa8532d36008650a8e8225711810449a475aab30808849a4552ef71a120088da2156a2a4220190419d6a99d00088d92156048cfbb6a8895638aa8220192419d672473bd5878a88072473ad9878a880b2471acd877a880b24719d1877a88089180b2a8e3091204a8d120cf2ae16b11408b268119d5951f6120078a88c342f20088da214f151120188dbc1cba4a06b21a40094f14a900188bbb989352480088fb299161140b3a6811a155100eb326685523a1140b3228119d3b114063a6811a15b2142a49e401a0db4a06a21a40094f5101063aa695d23742c620192409545100ca5a2674d2302854231c895a2762a82201d241a1760086b3a6a1221595df4120078a88c35ab00088d9214f15a500188bab9897100c9d9225522770086b42aa1224d89df2b51456a040201569b228a3ce348d779d5c56c0c048d759d9c56c0c0558808b268119d50088c81aaab3a69010469b2a883aebb5142921e401a0d40a920188dbc1cb302121214eb51a50104862a26952ef01048551e684aedab236010477a9126d236120079a88eade2c010477a912addf2120078a88c8d942a21e401a4d12acc010d34ba15a9df69c5456a04071a540088db215181a880088fb29939b142201d441a17a36f04484b7180401a8f1214d2c6d365142201d241a16626f27408ba1802731422021441a57032a923a071aef2042ed3484b2bd14342ae010499b1564b0809baaa11a1705a69231c71aeb004aad120cf2ae1613a76018898b154,
  0x1182a2ad0449e76284e010c9bc254100927198bbc2a9011c262ad24522765a64a2a260090f0095041a8eb49a5200d41290fbca0d200cc12911b524f2004e3410bada4d71016530478d11261017550477c910300901214dbca8f100903398bada6961016550477c9101008871acd942ab81812121457d2cc20054331c98da6b2004c33a099daab2004c81a49abaeb01182a2af0449e761016129077d2501009061acbaba6902892120cdac1d630808849c55d6cc1180e859056d64a7008281acd44aab7100c858c35d6480114c11913b3a15009062315375a91100864494d85a8f1290c010d3b3a15]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x1cb2da8df22e871891e37c8b91be45d8df22f05ebc8434433a1b7c290cdcab86be64a2f5cce1a219c8cbcae066e55a32f2b0186b630c70cec61ad8030d6c1186b5f0bd791c5daabe2f5cd4176aaf0b699dc5875842b0b741506bc89f52745220dc28e10213ea5109b19bc493676249da012cd8f89276e0493b72230f8311005c88605b04114f21f06ca0e080a07825843b9b741c2ee90da7e286d3ff8341a60198c08056d5e82b6be415b3b80cd9a003877301c3af821210a1807330be7dc03f53cc1ce386168c5f0ae7f8853449827b79a13db4809ee0204753c8241efe11d43503876a042420c2121080fd4f40738e203788b41754280cd9a205d82582b6af81255b608543603877281c3b800e1d7a0600ac02802e00210480804d60351a4012de68090e88031da800840c),
      (57, 0x2f56c72632cc0df22dc6f917037c8b41be45b0df22cc977bf037c8b51be4590df23f46f91fc37c8fb1be47e12909e45ead9a494d962472fb12397e091cc2a2dca8e23e543107601483aff82f57a62065a48dbe1187db7484667101e39ac8fb6e888b822444bce221f9680fb6e8c84d40e3edba117ab9b10327e883ef063eda5317ab9990327e47fe90e3eda511eb37f8f1cd6077860a38ddd51c62480e9781472cb5e3965b61c6eea0e3123874bc083965ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (11, 0xdf23fca535e8426f161f6d3c947985ca1b72450da3c27913593b7f4c9dbf744d3637)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0xd9b0006cd7df2c9b6e963060897612e6cd7ff366bff190fe50d67fa26aa1f72bcb3f9a462b8d023e0643fa7321fd4198feb0ce77b6643fb1331fd6994ef78c87f60643f92321fc998efe2cc76aa261374221378c0fb69e89dbfac62d0bd2c9b6e164db78b182f258c17c309b6a116e9088960f443f04e1f6d29183a8107db49e5bf2ab286d1f13b7f509dbf764edf992ff5d49436940bdae545d0abe2e707b96fc9dcb4d6865936e32c9b740a441e0b1830c58c1872c60c412edb8caf4df2070ed50c039683f53d4adc48255a17206f1171536b0c1bc45853cafd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x380590a5a67cd266e828c6efd48efd8a54db6d2982e89336d3475d20a37c13518d3e891dfaf494d79231bbf123bf5c83479828f2fa147984d06907a90d80441a41ca3dddc912cdf287734b476088a37cb3d18d3e48347f545bb5320d1fbd15e90c8966f443b9a520d3b5511ef4e87734741a67221bcadd0de55e834d7942eb5fa175af5069dbc8473d241a67520b95ccdf4cec813ac14005b99fc35e0bdba947e0b8f2e70801479a14a3ccf27e0b8d3e8b5b9f0024c4302d66e09213d07ee1ef36e0f45cda6e08d837045a1b82478f26a300fd55d3c66c01b82488ef92b47614ab0da7e21d4340015b5d60ad9c50847f49d3251427b7e073dabb08ea780483df4211fd0108fe7390040802104401081071a0fe3805621be9948dc15d46e0ad937057c1b78510dc15f26de126),
      (38, 0x142a51a5936e24e85da282aa54b183084bb6e1380548a7ef7ad3f7d4c9ebd4f29d3dc93b7e804b3624249db44e85e12726cb13634fa249e6005d82382b6ac8e013989ad55a01a01ea65bb6815b5627009ce07ea6b039c70827b784700a9007ea6ba63bb64066f1098eca700d6821c02c40e0164097c02c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x534ebb29d176d4e8bb0a69b1e534ec129a76214b4d84a253b551e508a90ab61479420a253b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 9 510 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x60283629a6c3d723066b89db25c4f2f2e2797d4d3ae6b230e6580b862c05bcd647a62ca64ac64b905b2300ad602e1ab23d2e636bea2c05c098fd1a2af3e1a5761e12b5cecd8dbd62c53d4a542a072a150c5602d0c9536e14a60c2b12db8958c470c3462512cd96096766185552ac160fb602836afc784d7e3c28be1bab5f8f08afc78497c3754bd172c5e8b96af04e05779c3ebbce215d1d6929a6c714d3630a69b1b5c8c172e276d5713b6eb89e615c4f312e2798d4d3afea69d85534ec32deda856463dab7b04d580b552c05b25602d70b23db5580b47ac8f5856cdffab573ce5a1c752c569fd67e098aa4a5655253d2c05b29647b62b23d5b56b9da2c568c5602d7ea9e79f579ee92bb0f895d8744a9d31856b9daab188b5549432abe9965524f12a74be550a864a85435),
      (4, 0x12cd95896765d855528cb6853)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 1, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 5, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 5, 4, 1, 0, 3, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 4, 1, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (47, 0x39cfd65d6aab2ea720674ed59ba22735ce7846e1bba07332ab3974f79c813cee305ec7146f6b86ee89c0a0b2df5b216f5f06364c781b26212d930df6ca747b77c6edb29cccd94e4a6ef9d8b73390db10166db00716a87f6b6534c1b4a722d94d036c414eb5e3055ac0786d50e2a6a4b43b522b15a61aa0d28001688d98b3a5c35a218a4d0803a678010b3a2c859b005acc7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (78, 0x23d92dd1de1418e1fbdc6f67ae35ee1d19f23b8ba9e1c61173a2ed1b316e4a48aacd645566c62ab35d1149ce8a24e0c452836278dcf1149d989e4fa4484b1a24315f114a4388a53a42f261a1792cb1064a5848c5ac3f544a1fa7d10fd3e786dddd43a47ce1b492b0d98b1864ca842f26221792cf0a50a9848c5bc03661a102d21073c28839df141a36ee0ad632f859867bcb83c13ac66072d21021af680e893c03bb29fe366afe84107e82b9bf0100df60820fa03a47d01d53c6f0a1f3366af86eca778b83bde83a9ef1c44f651277acd7b3c20e91e90806f303297906ddbc6ef89e10754ef0e22770562bb85a1ddb1aa0ec0001)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1591
