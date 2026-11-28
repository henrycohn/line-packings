module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2539

private def images : List Nat := [
  0x1480fa208665951755834cec601151ac00d918445590f1a6cbacdcc200d06c85581808b288e1de498d18a200cea2a20232c71a66e5d5c34cec601191051e454ae919db0951e022ac71a62cb405371808a288c141c40198b4ced40326233ac92aeb005222332c92ae6e03224552e919df2121460118f8ced555220232c71a66e0405371808a288c049e022a871a62c02a20232871a66e9d9834c6860114f04d834c6860114f48e6ead9878a88020191a5a6672d23b01d351186855231d2cb4cdcc200d033988100959c5568485571808b288c48e6ebd5878a880658ca2004eac112638ca20050bc9145c1c34d6c601193142a4019cd5a676b8e6eaa5878a88014a04019cd5a6b63ca917d9481008c052ec22a2f38d33052cc22a2f38d33b88119288675189ba0538180aa308e04ae61220f69575052461220f69577bc05371808a288c940d44080eb308aa3e2022ac71a66c54660232c71a6aeab9834cec601151b39834ce860115103e2022a871a66c12214510179b8ccbca0022a871a5ec0115682055930ce1221251015b38cca5e234be460114db46634be860114d95e834be060114da808e408d0bc98b3de2d7d6440090b8090a200d3bd18f6009671852ac10b50090408d69d5cd3005473092bc5496d6077de420114950090408d4bcdcd85aa022a471a5ec5cea34c6c60118f5de634c6860118f1da097d6440198b6009471852b410b6da077d642011498008e408d2bd18b8090a200d59d98f84ae022a871a5ec8de834be460114d056234be460114dada434be060114da5e434be060114d341c0122456de8a159c0332854c64a15a20332854be4a34a00122856beca342e0122456be8a90090408d6aadcd5090c200d7acdd19090a200d5bc58f65a2022a833be4833282011497de5013a60332c54c68a33ac40090b6d61213ac40198b4c6921220c300977c954122060114d7de5480916718159288ca0096718509b50b331c8100938d954acda77de0201149121cc30095bc152331c8100959c556332c8100938bd54619ca20055bc1128c9477dea0121a50090a200d59c58f95a0022a871a5ec9d5634c6c60118f55240232c71a62e1220c30095bbd5204a0022a871a5ec0090c200d59add1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 5, 7, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 7, 6, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (74, 0x44af69e94ea301c4c5c1904b0af41616552c2cc2585864b0afd88966e1f3f105448989c913161668112c5c2259a0903aa9d06ab380b2e2257a0dce6d1a9616331bd4603878b83211705d12c2bda585974b0b3016166e112c3c225864b0b00961613112cc23e7e5470f329086332a244e5018649c913920633230c322259807cfc3908755112cba2259547cfca0e1e641a2c2c30799060f32889613170b2e28736848a75079f940f3f2a1e7e1c3cfc4089601112bf61e7e4c300240586420b0c821617441c70f048dea071c4c0a1aac0c02400009d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (53, 0x3298395f1b2ac416d5808d28896222c2c04be368180f46af8d96480baa901705688d2a611a1591b1e90170174c1ca711a15a3d1a22580930f41ac8d99570b6a8e17011c2e0aa8d95531b1eaa36591c2eaaa8da0531b329616952c2d32585a84b0b4ea01625388d7a61e6a4b0b64603645202eb2385bf071b128e174c1c6c3a285a5450b4e8a16a1142d32285ab450b54860119042c49f858c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (19, 0x9846bcc06c4a405bf4e3cd460361d202e9a385d6071b228a16c92c2d5a585aa670b189879c92c2d9980d8e480ba88e17501c6c72285b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 5 19 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0xe82c49c439cb886c16e0e84dc1d31cc2df38873a730ba4e21b09b839f3707276d0b5ada16b1ac31d34858e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 7, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x7f1996fe334dfc66a3f8cd67f19aafe3331f488bbe91187d2254fa4481f488f3e91217d221afa4439f48913e911f7d220cfa4411f4882bf8ca57f194f3243f66487f3e91087d220f2d322e51b2e4951be965a4728d96a49cd2c8261a904c3320986e3cab546964e8d2c9f153dca0d30f44e73e862adb085f9a10bf3beb95b7d72b8fae569f5ca941a62c7d729afae5120d315beb943805bccfe33c1fc6673f8ccf7d2204fa440df48803f8c8b7f18e8fe31d9f487bbe90f27d21e6fa43b9f48763e90ed7f1946fa43e9ec65a3d8cb77b1988f632a9ec6563d8cae7b1964f632adec656bd8cc67b197ef632f9ec65ebd8ca97b1960f632cde4602bc8c07791804f23011e46033c8bfe791806ee025ddc04abb8096),
      (72, 0x99730332e5fa65cbfcdab32aa220efe3235fc63c3f8c79992253324492648933f8ca699224b5030c264891bd8ce47b19b0f63375ec670bd8cdba499134cfcda92645522d20a45a4348b48a65cb74cb96a9972d932e64e65cc8ccb9929b565efe3231fc63abf8c7799222d3244426488a4c91339922633244c9fc6524c91127b19caf63365ec66f3d8ce67b19b4f6337dec671511cd2a239a944bfc5f5cbe50b65ba158b53ce2c9f5cb43eb97d7d72f6fae58e0d30fbeb9629d2733366f52016ee41a0607f19e2fe33c9fc679bf8cd0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (85, 0x6b0cc1d61981ac330b5465d67c339cf8675a50ceedd6aae4b1dad051ff8a25dedc79d578880cf867192c36f30389dbad2cc9619b92c6d72d779628974b71e055e22060d1c741a39783473742d35e0d1c6c1a396834721068e660d1cd41a39d83471f068e620d1ce64ad4a834719068e5714480648f2dc91ee1068e4a0d1c8c1a3948347278c17a20d1dd41a3bb834779068ef7144b9db8e78c346a5868d570d1a8d0b4fec346a9868d4f0061a5f899cbd0bdf068f9e0d1f141a3ea8347d7068fb2e84e4d0b4e4a169c7068f9a0d1f0c1a3e98347c9723ede0d1f441a3e3b763c56ec3860d1f2da81f1b300e9620292bc3e9d68069)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2539
