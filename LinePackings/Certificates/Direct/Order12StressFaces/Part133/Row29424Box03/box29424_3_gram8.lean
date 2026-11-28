module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

/-! # Gram checks for row 29424 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram7_left.bind (run row29424Orientation.signs 2 0x87608420))).map Grid.toRows)
private def box29424_3_gram8_run0 : Option (Grid 12) := box29424_3_gram8_run0Rows.map Grid.ofRows
private theorem box29424_3_gram8_run0_eq : (box29424_3_gram7_left.bind (run row29424Orientation.signs 2 0x87608420)) = box29424_3_gram8_run0 := by decide +kernel

private theorem box29424_3_gram8_run : box29424_3_gram7_left.bind (run row29424Orientation.signs 2 0x87608420) = box29424_3_gram8_run0 :=
  box29424_3_gram8_run0_eq

private def box29424_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram8_run0 0 0 2 4 (-140895477128840) false).map Grid.toRows)
private def box29424_3_gram8_left : Option (Grid 12) := box29424_3_gram8_leftRows.map Grid.ofRows
private theorem box29424_3_gram8_left_eq : splitChild? row29424Orientation.signs box29424_3_gram8_run0 0 0 2 4 (-140895477128840) false = box29424_3_gram8_left := by decide +kernel

private def box29424_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram8_run0 0 0 2 4 (-140895477128840) true).map Grid.toRows)
private def box29424_3_gram8_right : Option (Grid 12) := box29424_3_gram8_rightRows.map Grid.ofRows
private theorem box29424_3_gram8_right_eq : splitChild? row29424Orientation.signs box29424_3_gram8_run0 0 0 2 4 (-140895477128840) true = box29424_3_gram8_right := by decide +kernel

private def box29424_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram8_left.bind (run row29424Orientation.signs 8 0x80748764847287627642423121408420))).map Grid.toRows)
private def box29424_3_gram9_run0 : Option (Grid 12) := box29424_3_gram9_run0Rows.map Grid.ofRows
private theorem box29424_3_gram9_run0_eq : (box29424_3_gram8_left.bind (run row29424Orientation.signs 8 0x80748764847287627642423121408420)) = box29424_3_gram9_run0 := by decide +kernel

private theorem box29424_3_gram9_run : box29424_3_gram8_left.bind (run row29424Orientation.signs 8 0x80748764847287627642423121408420) = box29424_3_gram9_run0 :=
  box29424_3_gram9_run0_eq

def box29424_3_gram9 : Tree 12 := .close 8 0x80748764847287627642423121408420
private theorem box29424_3_gram9_checked : box29424_3_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram9_run (by decide +kernel)

private def box29424_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram8_right.bind (run row29424Orientation.signs 12 0x908383407082847283418740814084728740812084727642))).map Grid.toRows)
private def box29424_3_gram10_run0 : Option (Grid 12) := box29424_3_gram10_run0Rows.map Grid.ofRows
private theorem box29424_3_gram10_run0_eq : (box29424_3_gram8_right.bind (run row29424Orientation.signs 12 0x908383407082847283418740814084728740812084727642)) = box29424_3_gram10_run0 := by decide +kernel

private theorem box29424_3_gram10_run : box29424_3_gram8_right.bind (run row29424Orientation.signs 12 0x908383407082847283418740814084728740812084727642) = box29424_3_gram10_run0 :=
  box29424_3_gram10_run0_eq

private def box29424_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram10_run0 0 0 0 8 (136825709519921) false).map Grid.toRows)
private def box29424_3_gram10_left : Option (Grid 12) := box29424_3_gram10_leftRows.map Grid.ofRows
private theorem box29424_3_gram10_left_eq : splitChild? row29424Orientation.signs box29424_3_gram10_run0 0 0 0 8 (136825709519921) false = box29424_3_gram10_left := by decide +kernel

private def box29424_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram10_run0 0 0 0 8 (136825709519921) true).map Grid.toRows)
private def box29424_3_gram10_right : Option (Grid 12) := box29424_3_gram10_rightRows.map Grid.ofRows
private theorem box29424_3_gram10_right_eq : splitChild? row29424Orientation.signs box29424_3_gram10_run0 0 0 0 8 (136825709519921) true = box29424_3_gram10_right := by decide +kernel

private def box29424_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram10_left.bind (run row29424Orientation.signs 32 0xa08421747082762197803280a47084709740874083407340714050737082a471547187407140a09885a7a186a68461749043a0827082a67286727541762194808470874081407140a28770829041948087408420))).map Grid.toRows)
private def box29424_3_gram11_run0 : Option (Grid 12) := box29424_3_gram11_run0Rows.map Grid.ofRows
private theorem box29424_3_gram11_run0_eq : (box29424_3_gram10_left.bind (run row29424Orientation.signs 32 0xa08421747082762197803280a47084709740874083407340714050737082a471547187407140a09885a7a186a68461749043a0827082a67286727541762194808470874081407140a28770829041948087408420)) = box29424_3_gram11_run0 := by decide +kernel

private def box29424_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram11_run0.bind (run row29424Orientation.signs 10 0xa08421747082762197803280a470847097408740))).map Grid.toRows)
private def box29424_3_gram11_run32 : Option (Grid 12) := box29424_3_gram11_run32Rows.map Grid.ofRows
private theorem box29424_3_gram11_run32_eq : (box29424_3_gram11_run0.bind (run row29424Orientation.signs 10 0xa08421747082762197803280a470847097408740)) = box29424_3_gram11_run32 := by decide +kernel

private theorem box29424_3_gram11_run : box29424_3_gram10_left.bind (run row29424Orientation.signs 42 0xa08421747082762197803280a47084709740874083407340714050737082a471547187407140a09885a7a186a68461749043a0827082a67286727541762194808470874081407140a28770829041948087408420) = box29424_3_gram11_run32 :=
  run_from_eq row29424Orientation.signs 32 10 0xa08421747082762197803280a47084709740874083407340714050737082a471547187407140a09885a7a186a68461749043a0827082a67286727541762194808470874081407140a28770829041948087408420 box29424_3_gram11_run0_eq (box29424_3_gram11_run32_eq)

private def box29424_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram11_run32 0 0 2 4 (-121279228397986) false).map Grid.toRows)
private def box29424_3_gram11_left : Option (Grid 12) := box29424_3_gram11_leftRows.map Grid.ofRows
private theorem box29424_3_gram11_left_eq : splitChild? row29424Orientation.signs box29424_3_gram11_run32 0 0 2 4 (-121279228397986) false = box29424_3_gram11_left := by decide +kernel

private def box29424_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram11_run32 0 0 2 4 (-121279228397986) true).map Grid.toRows)
private def box29424_3_gram11_right : Option (Grid 12) := box29424_3_gram11_rightRows.map Grid.ofRows
private theorem box29424_3_gram11_right_eq : splitChild? row29424Orientation.signs box29424_3_gram11_run32 0 0 2 4 (-121279228397986) true = box29424_3_gram11_right := by decide +kernel

private def box29424_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram11_left.bind (run row29424Orientation.signs 32 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7a187a087a386a186b16550a46584a084a6746174217487647682708286728472716270627642814280426042913292818621a470847087408540324081408420))).map Grid.toRows)
private def box29424_3_gram12_run0 : Option (Grid 12) := box29424_3_gram12_run0Rows.map Grid.ofRows
private theorem box29424_3_gram12_run0_eq : (box29424_3_gram11_left.bind (run row29424Orientation.signs 32 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7a187a087a386a186b16550a46584a084a6746174217487647682708286728472716270627642814280426042913292818621a470847087408540324081408420)) = box29424_3_gram12_run0 := by decide +kernel

private def box29424_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram12_run0.bind (run row29424Orientation.signs 22 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7))).map Grid.toRows)
private def box29424_3_gram12_run32 : Option (Grid 12) := box29424_3_gram12_run32Rows.map Grid.ofRows
private theorem box29424_3_gram12_run32_eq : (box29424_3_gram12_run0.bind (run row29424Orientation.signs 22 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7)) = box29424_3_gram12_run32 := by decide +kernel

private theorem box29424_3_gram12_run : box29424_3_gram11_left.bind (run row29424Orientation.signs 54 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7a187a087a386a186b16550a46584a084a6746174217487647682708286728472716270627642814280426042913292818621a470847087408540324081408420) = box29424_3_gram12_run32 :=
  run_from_eq row29424Orientation.signs 32 22 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7a187a087a386a186b16550a46584a084a6746174217487647682708286728472716270627642814280426042913292818621a470847087408540324081408420 box29424_3_gram12_run0_eq (box29424_3_gram12_run32_eq)

def box29424_3_gram12 : Tree 12 := .close 54 0xb1a5ba85a17585a475a3b192913254819281b861b2617541a4708470a37032708540734081407140541085a7a187a087a386a186b16550a46584a084a6746174217487647682708286728472716270627642814280426042913292818621a470847087408540324081408420
private theorem box29424_3_gram12_checked : box29424_3_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram12_run (by decide +kernel)

private def box29424_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram11_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a05196218621842163216021a670a470834081402130832081203210a186b16550a4a6846584a084a67461746074867284727642973291329281a470974032402140))).map Grid.toRows)
private def box29424_3_gram13_run0 : Option (Grid 12) := box29424_3_gram13_run0Rows.map Grid.ofRows
private theorem box29424_3_gram13_run0_eq : (box29424_3_gram11_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a05196218621842163216021a670a470834081402130832081203210a186b16550a4a6846584a084a67461746074867284727642973291329281a470974032402140)) = box29424_3_gram13_run0 := by decide +kernel

private def box29424_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram13_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a051))).map Grid.toRows)
private def box29424_3_gram13_run32 : Option (Grid 12) := box29424_3_gram13_run32Rows.map Grid.ofRows
private theorem box29424_3_gram13_run32_eq : (box29424_3_gram13_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a051)) = box29424_3_gram13_run32 := by decide +kernel

private def box29424_3_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram13_run32.bind (run row29424Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box29424_3_gram13_run64 : Option (Grid 12) := box29424_3_gram13_run64Rows.map Grid.ofRows
private theorem box29424_3_gram13_run64_eq : (box29424_3_gram13_run32.bind (run row29424Orientation.signs 1 0x91b6)) = box29424_3_gram13_run64 := by decide +kernel

private theorem box29424_3_gram13_run : box29424_3_gram11_right.bind (run row29424Orientation.signs 65 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a05196218621842163216021a670a470834081402130832081203210a186b16550a4a6846584a084a67461746074867284727642973291329281a470974032402140) = box29424_3_gram13_run64 :=
  run_from_eq row29424Orientation.signs 32 33 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a05196218621842163216021a670a470834081402130832081203210a186b16550a4a6846584a084a67461746074867284727642973291329281a470974032402140 box29424_3_gram13_run0_eq (run_from_eq row29424Orientation.signs 32 1 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a051 box29424_3_gram13_run32_eq (box29424_3_gram13_run64_eq))

def box29424_3_gram13 : Tree 12 := .close 65 0x91b6b1a5ba73ba63b763b392b7629281b2616321a670a3707340213081203210a398b396a386a186b165a6846584a084b19270828732913296819281a971b261a05196218621842163216021a670a470834081402130832081203210a186b16550a4a6846584a084a67461746074867284727642973291329281a470974032402140
private theorem box29424_3_gram13_checked : box29424_3_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram13_run (by decide +kernel)

def box29424_3_gram11 : Tree 12 := .split 42 0xa08421747082762197803280a47084709740874083407340714050737082a471547187407140a09885a7a186a68461749043a0827082a67286727541762194808470874081407140a28770829041948087408420 2 4 (-121279228397986) box29424_3_gram12 box29424_3_gram13
private theorem box29424_3_gram11_checked : box29424_3_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram11_run box29424_3_gram11_left_eq box29424_3_gram11_right_eq box29424_3_gram12_checked box29424_3_gram13_checked

private def box29424_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram10_right.bind (run row29424Orientation.signs 10 0x617421747541762132707140b165708265818140))).map Grid.toRows)
private def box29424_3_gram14_run0 : Option (Grid 12) := box29424_3_gram14_run0Rows.map Grid.ofRows
private theorem box29424_3_gram14_run0_eq : (box29424_3_gram10_right.bind (run row29424Orientation.signs 10 0x617421747541762132707140b165708265818140)) = box29424_3_gram14_run0 := by decide +kernel

private theorem box29424_3_gram14_run : box29424_3_gram10_right.bind (run row29424Orientation.signs 10 0x617421747541762132707140b165708265818140) = box29424_3_gram14_run0 :=
  box29424_3_gram14_run0_eq

private def box29424_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram14_run0 0 0 2 4 (-121279228397986) false).map Grid.toRows)
private def box29424_3_gram14_left : Option (Grid 12) := box29424_3_gram14_leftRows.map Grid.ofRows
private theorem box29424_3_gram14_left_eq : splitChild? row29424Orientation.signs box29424_3_gram14_run0 0 0 2 4 (-121279228397986) false = box29424_3_gram14_left := by decide +kernel

private def box29424_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram14_run0 0 0 2 4 (-121279228397986) true).map Grid.toRows)
private def box29424_3_gram14_right : Option (Grid 12) := box29424_3_gram14_rightRows.map Grid.ofRows
private theorem box29424_3_gram14_right_eq : splitChild? row29424Orientation.signs box29424_3_gram14_run0 0 0 2 4 (-121279228397986) true = box29424_3_gram14_right := by decide +kernel

private def box29424_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram14_left.bind (run row29424Orientation.signs 32 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043a07270629132968165819481928165715471942132708740734063408140a2876084617421746074867284727162706276426042913292818740324081408420))).map Grid.toRows)
private def box29424_3_gram15_run0 : Option (Grid 12) := box29424_3_gram15_run0Rows.map Grid.ofRows
private theorem box29424_3_gram15_run0_eq : (box29424_3_gram14_left.bind (run row29424Orientation.signs 32 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043a07270629132968165819481928165715471942132708740734063408140a2876084617421746074867284727162706276426042913292818740324081408420)) = box29424_3_gram15_run0 := by decide +kernel

private def box29424_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram15_run0.bind (run row29424Orientation.signs 22 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043))).map Grid.toRows)
private def box29424_3_gram15_run32 : Option (Grid 12) := box29424_3_gram15_run32Rows.map Grid.ofRows
private theorem box29424_3_gram15_run32_eq : (box29424_3_gram15_run0.bind (run row29424Orientation.signs 22 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043)) = box29424_3_gram15_run32 := by decide +kernel

private theorem box29424_3_gram15_run : box29424_3_gram14_left.bind (run row29424Orientation.signs 54 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043a07270629132968165819481928165715471942132708740734063408140a2876084617421746074867284727162706276426042913292818740324081408420) = box29424_3_gram15_run32 :=
  run_from_eq row29424Orientation.signs 32 22 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043a07270629132968165819481928165715471942132708740734063408140a2876084617421746074867284727162706276426042913292818740324081408420 box29424_3_gram15_run0_eq (box29424_3_gram15_run32_eq)

def box29424_3_gram15 : Tree 12 := .close 54 0x816585a4617465b3b3928672b29192815471b26176216321a470714065b9a09885a7a087b396b16595439043a07270629132968165819481928165715471942132708740734063408140a2876084617421746074867284727162706276426042913292818740324081408420
private theorem box29424_3_gram15_checked : box29424_3_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram15_run (by decide +kernel)

private def box29424_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram14_right.bind (run row29424Orientation.signs 32 0x87a575b3b763b753b392928185615361b261862185a7b16575b365b3b763b392b192b7628732913265b19281b261b3216321213081203210b16565846174b192764291329281b2613240814021408420))).map Grid.toRows)
private def box29424_3_gram16_run0 : Option (Grid 12) := box29424_3_gram16_run0Rows.map Grid.ofRows
private theorem box29424_3_gram16_run0_eq : (box29424_3_gram14_right.bind (run row29424Orientation.signs 32 0x87a575b3b763b753b392928185615361b261862185a7b16575b365b3b763b392b192b7628732913265b19281b261b3216321213081203210b16565846174b192764291329281b2613240814021408420)) = box29424_3_gram16_run0 := by decide +kernel

private def box29424_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram16_run0.bind (run row29424Orientation.signs 8 0x87a575b3b763b753b392928185615361))).map Grid.toRows)
private def box29424_3_gram16_run32 : Option (Grid 12) := box29424_3_gram16_run32Rows.map Grid.ofRows
private theorem box29424_3_gram16_run32_eq : (box29424_3_gram16_run0.bind (run row29424Orientation.signs 8 0x87a575b3b763b753b392928185615361)) = box29424_3_gram16_run32 := by decide +kernel

private theorem box29424_3_gram16_run : box29424_3_gram14_right.bind (run row29424Orientation.signs 40 0x87a575b3b763b753b392928185615361b261862185a7b16575b365b3b763b392b192b7628732913265b19281b261b3216321213081203210b16565846174b192764291329281b2613240814021408420) = box29424_3_gram16_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0x87a575b3b763b753b392928185615361b261862185a7b16575b365b3b763b392b192b7628732913265b19281b261b3216321213081203210b16565846174b192764291329281b2613240814021408420 box29424_3_gram16_run0_eq (box29424_3_gram16_run32_eq)

def box29424_3_gram16 : Tree 12 := .close 40 0x87a575b3b763b753b392928185615361b261862185a7b16575b365b3b763b392b192b7628732913265b19281b261b3216321213081203210b16565846174b192764291329281b2613240814021408420
private theorem box29424_3_gram16_checked : box29424_3_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram16_run (by decide +kernel)

def box29424_3_gram14 : Tree 12 := .split 10 0x617421747541762132707140b165708265818140 2 4 (-121279228397986) box29424_3_gram15 box29424_3_gram16
private theorem box29424_3_gram14_checked : box29424_3_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram14_run box29424_3_gram14_left_eq box29424_3_gram14_right_eq box29424_3_gram15_checked box29424_3_gram16_checked

def box29424_3_gram10 : Tree 12 := .split 12 0x908383407082847283418740814084728740812084727642 0 8 (136825709519921) box29424_3_gram11 box29424_3_gram14
private theorem box29424_3_gram10_checked : box29424_3_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram10_run box29424_3_gram10_left_eq box29424_3_gram10_right_eq box29424_3_gram11_checked box29424_3_gram14_checked

def box29424_3_gram8 : Tree 12 := .split 2 0x87608420 2 4 (-140895477128840) box29424_3_gram9 box29424_3_gram10
theorem box29424_3_gram8_checked : box29424_3_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram8_run box29424_3_gram8_left_eq box29424_3_gram8_right_eq box29424_3_gram9_checked box29424_3_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
