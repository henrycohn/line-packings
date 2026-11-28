module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09.Bounds

/-! # Gram checks for row 26397 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_9_gram1_run0 : Option (Grid 12) := box26397_9_gram1_run0Rows.map Grid.ofRows
private theorem box26397_9_gram1_run0_eq : (box26397_9_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_9_gram1_run0 := by decide +kernel

private theorem box26397_9_gram1_run : box26397_9_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_9_gram1_run0 :=
  box26397_9_gram1_run0_eq

private def box26397_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram1_run0 0 0 2 4 (-106880843555576) false).map Grid.toRows)
private def box26397_9_gram1_left : Option (Grid 12) := box26397_9_gram1_leftRows.map Grid.ofRows
private theorem box26397_9_gram1_left_eq : splitChild? row26397Orientation.signs box26397_9_gram1_run0 0 0 2 4 (-106880843555576) false = box26397_9_gram1_left := by decide +kernel

private def box26397_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram1_run0 0 0 2 4 (-106880843555576) true).map Grid.toRows)
private def box26397_9_gram1_right : Option (Grid 12) := box26397_9_gram1_rightRows.map Grid.ofRows
private theorem box26397_9_gram1_right_eq : splitChild? row26397Orientation.signs box26397_9_gram1_run0 0 0 2 4 (-106880843555576) true = box26397_9_gram1_right := by decide +kernel

private def box26397_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140))).map Grid.toRows)
private def box26397_9_gram2_run0 : Option (Grid 12) := box26397_9_gram2_run0Rows.map Grid.ofRows
private theorem box26397_9_gram2_run0_eq : (box26397_9_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140)) = box26397_9_gram2_run0 := by decide +kernel

private theorem box26397_9_gram2_run : box26397_9_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140) = box26397_9_gram2_run0 :=
  box26397_9_gram2_run0_eq

private def box26397_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram2_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box26397_9_gram2_left : Option (Grid 12) := box26397_9_gram2_leftRows.map Grid.ofRows
private theorem box26397_9_gram2_left_eq : splitChild? row26397Orientation.signs box26397_9_gram2_run0 0 0 4 7 (-161441033371360) false = box26397_9_gram2_left := by decide +kernel

private def box26397_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram2_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box26397_9_gram2_right : Option (Grid 12) := box26397_9_gram2_rightRows.map Grid.ofRows
private theorem box26397_9_gram2_right_eq : splitChild? row26397Orientation.signs box26397_9_gram2_run0 0 0 4 7 (-161441033371360) true = box26397_9_gram2_right := by decide +kernel

private def box26397_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784))).map Grid.toRows)
private def box26397_9_gram3_run0 : Option (Grid 12) := box26397_9_gram3_run0Rows.map Grid.ofRows
private theorem box26397_9_gram3_run0_eq : (box26397_9_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784)) = box26397_9_gram3_run0 := by decide +kernel

private theorem box26397_9_gram3_run : box26397_9_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784) = box26397_9_gram3_run0 :=
  box26397_9_gram3_run0_eq

def box26397_9_gram3 : Tree 12 := .close 3 0x74a9a497a784
private theorem box26397_9_gram3_checked : box26397_9_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram3_run (by decide +kernel)

private theorem box26397_9_gram4_run : box26397_9_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram2_right

private def box26397_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram2_right 0 0 2 4 (-141660124258648) false).map Grid.toRows)
private def box26397_9_gram4_left : Option (Grid 12) := box26397_9_gram4_leftRows.map Grid.ofRows
private theorem box26397_9_gram4_left_eq : splitChild? row26397Orientation.signs box26397_9_gram2_right 0 0 2 4 (-141660124258648) false = box26397_9_gram4_left := by decide +kernel

private def box26397_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram2_right 0 0 2 4 (-141660124258648) true).map Grid.toRows)
private def box26397_9_gram4_right : Option (Grid 12) := box26397_9_gram4_rightRows.map Grid.ofRows
private theorem box26397_9_gram4_right_eq : splitChild? row26397Orientation.signs box26397_9_gram2_right 0 0 2 4 (-141660124258648) true = box26397_9_gram4_right := by decide +kernel

private def box26397_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_9_gram5_run0 : Option (Grid 12) := box26397_9_gram5_run0Rows.map Grid.ofRows
private theorem box26397_9_gram5_run0_eq : (box26397_9_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_9_gram5_run0 := by decide +kernel

private theorem box26397_9_gram5_run : box26397_9_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_9_gram5_run0 :=
  box26397_9_gram5_run0_eq

def box26397_9_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_9_gram5_checked : box26397_9_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram5_run (by decide +kernel)

private def box26397_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram4_right.bind (run row26397Orientation.signs 9 0x529391326340a29763949674927471647642))).map Grid.toRows)
private def box26397_9_gram6_run0 : Option (Grid 12) := box26397_9_gram6_run0Rows.map Grid.ofRows
private theorem box26397_9_gram6_run0_eq : (box26397_9_gram4_right.bind (run row26397Orientation.signs 9 0x529391326340a29763949674927471647642)) = box26397_9_gram6_run0 := by decide +kernel

private theorem box26397_9_gram6_run : box26397_9_gram4_right.bind (run row26397Orientation.signs 9 0x529391326340a29763949674927471647642) = box26397_9_gram6_run0 :=
  box26397_9_gram6_run0_eq

private def box26397_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram6_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box26397_9_gram6_left : Option (Grid 12) := box26397_9_gram6_leftRows.map Grid.ofRows
private theorem box26397_9_gram6_left_eq : splitChild? row26397Orientation.signs box26397_9_gram6_run0 0 0 4 7 (-138420428953119) false = box26397_9_gram6_left := by decide +kernel

private def box26397_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram6_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box26397_9_gram6_right : Option (Grid 12) := box26397_9_gram6_rightRows.map Grid.ofRows
private theorem box26397_9_gram6_right_eq : splitChild? row26397Orientation.signs box26397_9_gram6_run0 0 0 4 7 (-138420428953119) true = box26397_9_gram6_right := by decide +kernel

private def box26397_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram6_left.bind (run row26397Orientation.signs 32 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b17571948574b964736475a3a7935293a273b043609290427532543291327132b47184719640634073a9b3876394329471946094a7847584967492747364716476428471))).map Grid.toRows)
private def box26397_9_gram7_run0 : Option (Grid 12) := box26397_9_gram7_run0Rows.map Grid.ofRows
private theorem box26397_9_gram7_run0_eq : (box26397_9_gram6_left.bind (run row26397Orientation.signs 32 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b17571948574b964736475a3a7935293a273b043609290427532543291327132b47184719640634073a9b3876394329471946094a7847584967492747364716476428471)) = box26397_9_gram7_run0 := by decide +kernel

private def box26397_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram7_run0.bind (run row26397Orientation.signs 32 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b1757194))).map Grid.toRows)
private def box26397_9_gram7_run32 : Option (Grid 12) := box26397_9_gram7_run32Rows.map Grid.ofRows
private theorem box26397_9_gram7_run32_eq : (box26397_9_gram7_run0.bind (run row26397Orientation.signs 32 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b1757194)) = box26397_9_gram7_run32 := by decide +kernel

private def box26397_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram7_run32.bind (run row26397Orientation.signs 23 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264))).map Grid.toRows)
private def box26397_9_gram7_run64 : Option (Grid 12) := box26397_9_gram7_run64Rows.map Grid.ofRows
private theorem box26397_9_gram7_run64_eq : (box26397_9_gram7_run32.bind (run row26397Orientation.signs 23 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264)) = box26397_9_gram7_run64 := by decide +kernel

private theorem box26397_9_gram7_run : box26397_9_gram6_left.bind (run row26397Orientation.signs 87 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b17571948574b964736475a3a7935293a273b043609290427532543291327132b47184719640634073a9b3876394329471946094a7847584967492747364716476428471) = box26397_9_gram7_run64 :=
  run_from_eq row26397Orientation.signs 32 55 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b17571948574b964736475a3a7935293a273b043609290427532543291327132b47184719640634073a9b3876394329471946094a7847584967492747364716476428471 box26397_9_gram7_run0_eq (run_from_eq row26397Orientation.signs 32 23 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b1757194 box26397_9_gram7_run32_eq (box26397_9_gram7_run64_eq))

def box26397_9_gram7 : Tree 12 := .close 87 0xa462a642a6b1a2b14231ba21b140612060b9b4a8a1b790b7b1a7a497b296b096a6b5a1b521b5b9a58475ba84b264b064a793759365935293b083ba73b9739573a2739273a253a14380436092753271327032b471b04190413290b9609640b7a8b4a873a8a497ba858475b17571948574b964736475a3a7935293a273b043609290427532543291327132b47184719640634073a9b3876394329471946094a7847584967492747364716476428471
private theorem box26397_9_gram7_checked : box26397_9_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram7_run (by decide +kernel)

private def box26397_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram6_right.bind (run row26397Orientation.signs 16 0x7194709475847364a29352939042913284716340a49763946094967492747642))).map Grid.toRows)
private def box26397_9_gram8_run0 : Option (Grid 12) := box26397_9_gram8_run0Rows.map Grid.ofRows
private theorem box26397_9_gram8_run0_eq : (box26397_9_gram6_right.bind (run row26397Orientation.signs 16 0x7194709475847364a29352939042913284716340a49763946094967492747642)) = box26397_9_gram8_run0 := by decide +kernel

private theorem box26397_9_gram8_run : box26397_9_gram6_right.bind (run row26397Orientation.signs 16 0x7194709475847364a29352939042913284716340a49763946094967492747642) = box26397_9_gram8_run0 :=
  box26397_9_gram8_run0_eq

private def box26397_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram8_run0 0 0 2 4 (-124270483907112) false).map Grid.toRows)
private def box26397_9_gram8_left : Option (Grid 12) := box26397_9_gram8_leftRows.map Grid.ofRows
private theorem box26397_9_gram8_left_eq : splitChild? row26397Orientation.signs box26397_9_gram8_run0 0 0 2 4 (-124270483907112) false = box26397_9_gram8_left := by decide +kernel

private def box26397_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram8_run0 0 0 2 4 (-124270483907112) true).map Grid.toRows)
private def box26397_9_gram8_right : Option (Grid 12) := box26397_9_gram8_rightRows.map Grid.ofRows
private theorem box26397_9_gram8_right_eq : splitChild? row26397Orientation.signs box26397_9_gram8_run0 0 0 2 4 (-124270483907112) true = box26397_9_gram8_right := by decide +kernel

private def box26397_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram8_left.bind (run row26397Orientation.signs 32 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793b962b462904275327132b271b261a4909640954093405410b176b175b165759432942194967492749174736450937642a0429042753254327132924032402140))).map Grid.toRows)
private def box26397_9_gram9_run0 : Option (Grid 12) := box26397_9_gram9_run0Rows.map Grid.ofRows
private theorem box26397_9_gram9_run0_eq : (box26397_9_gram8_left.bind (run row26397Orientation.signs 32 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793b962b462904275327132b271b261a4909640954093405410b176b175b165759432942194967492749174736450937642a0429042753254327132924032402140)) = box26397_9_gram9_run0 := by decide +kernel

private def box26397_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram9_run0.bind (run row26397Orientation.signs 16 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793))).map Grid.toRows)
private def box26397_9_gram9_run32 : Option (Grid 12) := box26397_9_gram9_run32Rows.map Grid.ofRows
private theorem box26397_9_gram9_run32_eq : (box26397_9_gram9_run0.bind (run row26397Orientation.signs 16 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793)) = box26397_9_gram9_run32 := by decide +kernel

private theorem box26397_9_gram9_run : box26397_9_gram8_left.bind (run row26397Orientation.signs 48 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793b962b462904275327132b271b261a4909640954093405410b176b175b165759432942194967492749174736450937642a0429042753254327132924032402140) = box26397_9_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 16 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793b962b462904275327132b271b261a4909640954093405410b176b175b165759432942194967492749174736450937642a0429042753254327132924032402140 box26397_9_gram9_run0_eq (box26397_9_gram9_run32_eq)

def box26397_9_gram9 : Tree 12 := .close 48 0xb974b7647642b95195409140541074b9b497b476b176b9a5b1755094ba74a793b962b462904275327132b271b261a4909640954093405410b176b175b165759432942194967492749174736450937642a0429042753254327132924032402140
private theorem box26397_9_gram9_checked : box26397_9_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram9_run (by decide +kernel)

private def box26397_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram8_right.bind (run row26397Orientation.signs 32 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532b061b0513290b9609640634091406140b175b165b96475a3a7935093b0839042604275327132b471b38775943294967492747364716480736072764270425432))).map Grid.toRows)
private def box26397_9_gram10_run0 : Option (Grid 12) := box26397_9_gram10_run0Rows.map Grid.ofRows
private theorem box26397_9_gram10_run0_eq : (box26397_9_gram8_right.bind (run row26397Orientation.signs 32 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532b061b0513290b9609640634091406140b175b165b96475a3a7935093b0839042604275327132b471b38775943294967492747364716480736072764270425432)) = box26397_9_gram10_run0 := by decide +kernel

private def box26397_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram10_run0.bind (run row26397Orientation.signs 16 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532))).map Grid.toRows)
private def box26397_9_gram10_run32 : Option (Grid 12) := box26397_9_gram10_run32Rows.map Grid.ofRows
private theorem box26397_9_gram10_run32_eq : (box26397_9_gram10_run0.bind (run row26397Orientation.signs 16 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532)) = box26397_9_gram10_run32 := by decide +kernel

private theorem box26397_9_gram10_run : box26397_9_gram8_right.bind (run row26397Orientation.signs 48 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532b061b0513290b9609640634091406140b175b165b96475a3a7935093b0839042604275327132b471b38775943294967492747364716480736072764270425432) = box26397_9_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 16 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532b061b0513290b9609640634091406140b175b165b96475a3a7935093b0839042604275327132b471b38775943294967492747364716480736072764270425432 box26397_9_gram10_run0_eq (box26397_9_gram10_run32_eq)

def box26397_9_gram10 : Tree 12 := .close 48 0x10b6b196b096b9a5b0649532b960b4603240ba97b497b9a532645293ba739532b061b0513290b9609640634091406140b175b165b96475a3a7935093b0839042604275327132b471b38775943294967492747364716480736072764270425432
private theorem box26397_9_gram10_checked : box26397_9_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram10_run (by decide +kernel)

def box26397_9_gram8 : Tree 12 := .split 16 0x7194709475847364a29352939042913284716340a49763946094967492747642 2 4 (-124270483907112) box26397_9_gram9 box26397_9_gram10
private theorem box26397_9_gram8_checked : box26397_9_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram8_run box26397_9_gram8_left_eq box26397_9_gram8_right_eq box26397_9_gram9_checked box26397_9_gram10_checked

def box26397_9_gram6 : Tree 12 := .split 9 0x529391326340a29763949674927471647642 4 7 (-138420428953119) box26397_9_gram7 box26397_9_gram8
private theorem box26397_9_gram6_checked : box26397_9_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram6_run box26397_9_gram6_left_eq box26397_9_gram6_right_eq box26397_9_gram7_checked box26397_9_gram8_checked

def box26397_9_gram4 : Tree 12 := .split 0 0x0 2 4 (-141660124258648) box26397_9_gram5 box26397_9_gram6
private theorem box26397_9_gram4_checked : box26397_9_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram4_run box26397_9_gram4_left_eq box26397_9_gram4_right_eq box26397_9_gram5_checked box26397_9_gram6_checked

def box26397_9_gram2 : Tree 12 := .split 3 0x924032402140 4 7 (-161441033371360) box26397_9_gram3 box26397_9_gram4
private theorem box26397_9_gram2_checked : box26397_9_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram2_run box26397_9_gram2_left_eq box26397_9_gram2_right_eq box26397_9_gram3_checked box26397_9_gram4_checked

private theorem box26397_9_gram11_run : box26397_9_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram1_right

private def box26397_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram1_right 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box26397_9_gram11_left : Option (Grid 12) := box26397_9_gram11_leftRows.map Grid.ofRows
private theorem box26397_9_gram11_left_eq : splitChild? row26397Orientation.signs box26397_9_gram1_right 0 0 4 7 (-161441033371360) false = box26397_9_gram11_left := by decide +kernel

private def box26397_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram1_right 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box26397_9_gram11_right : Option (Grid 12) := box26397_9_gram11_rightRows.map Grid.ofRows
private theorem box26397_9_gram11_right_eq : splitChild? row26397Orientation.signs box26397_9_gram1_right 0 0 4 7 (-161441033371360) true = box26397_9_gram11_right := by decide +kernel

private def box26397_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784))).map Grid.toRows)
private def box26397_9_gram12_run0 : Option (Grid 12) := box26397_9_gram12_run0Rows.map Grid.ofRows
private theorem box26397_9_gram12_run0_eq : (box26397_9_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784)) = box26397_9_gram12_run0 := by decide +kernel

private theorem box26397_9_gram12_run : box26397_9_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784) = box26397_9_gram12_run0 :=
  box26397_9_gram12_run0_eq

def box26397_9_gram12 : Tree 12 := .close 3 0x74a9a497a784
private theorem box26397_9_gram12_checked : box26397_9_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram12_run (by decide +kernel)

private theorem box26397_9_gram13_run : box26397_9_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram11_right

private def box26397_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram11_right 0 0 2 4 (-65099125208745) false).map Grid.toRows)
private def box26397_9_gram13_left : Option (Grid 12) := box26397_9_gram13_leftRows.map Grid.ofRows
private theorem box26397_9_gram13_left_eq : splitChild? row26397Orientation.signs box26397_9_gram11_right 0 0 2 4 (-65099125208745) false = box26397_9_gram13_left := by decide +kernel

private def box26397_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram11_right 0 0 2 4 (-65099125208745) true).map Grid.toRows)
private def box26397_9_gram13_right : Option (Grid 12) := box26397_9_gram13_rightRows.map Grid.ofRows
private theorem box26397_9_gram13_right_eq : splitChild? row26397Orientation.signs box26397_9_gram11_right 0 0 2 4 (-65099125208745) true = box26397_9_gram13_right := by decide +kernel

private theorem box26397_9_gram14_run : box26397_9_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram13_left

private def box26397_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram13_left 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box26397_9_gram14_left : Option (Grid 12) := box26397_9_gram14_leftRows.map Grid.ofRows
private theorem box26397_9_gram14_left_eq : splitChild? row26397Orientation.signs box26397_9_gram13_left 0 0 4 7 (-138420428953119) false = box26397_9_gram14_left := by decide +kernel

private def box26397_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram13_left 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box26397_9_gram14_right : Option (Grid 12) := box26397_9_gram14_rightRows.map Grid.ofRows
private theorem box26397_9_gram14_right_eq : splitChild? row26397Orientation.signs box26397_9_gram13_left 0 0 4 7 (-138420428953119) true = box26397_9_gram14_right := by decide +kernel

private def box26397_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram14_left.bind (run row26397Orientation.signs 32 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8b4a873a854b7b4a7b3a7a497ba858475857475a3a793607275327032736432646340631052936072704270947584a143904254a973a9a497a784927484727642))).map Grid.toRows)
private def box26397_9_gram15_run0 : Option (Grid 12) := box26397_9_gram15_run0Rows.map Grid.ofRows
private theorem box26397_9_gram15_run0_eq : (box26397_9_gram14_left.bind (run row26397Orientation.signs 32 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8b4a873a854b7b4a7b3a7a497ba858475857475a3a793607275327032736432646340631052936072704270947584a143904254a973a9a497a784927484727642)) = box26397_9_gram15_run0 := by decide +kernel

private def box26397_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram15_run0.bind (run row26397Orientation.signs 17 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8))).map Grid.toRows)
private def box26397_9_gram15_run32 : Option (Grid 12) := box26397_9_gram15_run32Rows.map Grid.ofRows
private theorem box26397_9_gram15_run32_eq : (box26397_9_gram15_run0.bind (run row26397Orientation.signs 17 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8)) = box26397_9_gram15_run32 := by decide +kernel

private theorem box26397_9_gram15_run : box26397_9_gram14_left.bind (run row26397Orientation.signs 49 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8b4a873a854b7b4a7b3a7a497ba858475857475a3a793607275327032736432646340631052936072704270947584a143904254a973a9a497a784927484727642) = box26397_9_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 17 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8b4a873a854b7b4a7b3a7a497ba858475857475a3a793607275327032736432646340631052936072704270947584a143904254a973a9a497a784927484727642 box26397_9_gram15_run0_eq (box26397_9_gram15_run32_eq)

def box26397_9_gram15 : Tree 12 := .close 49 0xa05450b15041a4b0b460b14054b7b064a0547593b083a043b041a04180415041b7a8b4a873a854b7b4a7b3a7a497ba858475857475a3a793607275327032736432646340631052936072704270947584a143904254a973a9a497a784927484727642
private theorem box26397_9_gram15_checked : box26397_9_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram15_run (by decide +kernel)

private def box26397_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642))).map Grid.toRows)
private def box26397_9_gram16_run0 : Option (Grid 12) := box26397_9_gram16_run0Rows.map Grid.ofRows
private theorem box26397_9_gram16_run0_eq : (box26397_9_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642)) = box26397_9_gram16_run0 := by decide +kernel

private theorem box26397_9_gram16_run : box26397_9_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642) = box26397_9_gram16_run0 :=
  box26397_9_gram16_run0_eq

private def box26397_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram16_run0 0 0 2 4 (-85989984382161) false).map Grid.toRows)
private def box26397_9_gram16_left : Option (Grid 12) := box26397_9_gram16_leftRows.map Grid.ofRows
private theorem box26397_9_gram16_left_eq : splitChild? row26397Orientation.signs box26397_9_gram16_run0 0 0 2 4 (-85989984382161) false = box26397_9_gram16_left := by decide +kernel

private def box26397_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram16_run0 0 0 2 4 (-85989984382161) true).map Grid.toRows)
private def box26397_9_gram16_right : Option (Grid 12) := box26397_9_gram16_rightRows.map Grid.ofRows
private theorem box26397_9_gram16_right_eq : splitChild? row26397Orientation.signs box26397_9_gram16_run0 0 0 2 4 (-85989984382161) true = box26397_9_gram16_right := by decide +kernel

private def box26397_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram16_left.bind (run row26397Orientation.signs 32 0x21b5b2644231b46021303210b497b9a5b1655293b083ba7380739532b9609640324021403210b3872194b9647364904260429132b4713290716063407140614063109274b0745293607276429042704232402140))).map Grid.toRows)
private def box26397_9_gram17_run0 : Option (Grid 12) := box26397_9_gram17_run0Rows.map Grid.ofRows
private theorem box26397_9_gram17_run0_eq : (box26397_9_gram16_left.bind (run row26397Orientation.signs 32 0x21b5b2644231b46021303210b497b9a5b1655293b083ba7380739532b9609640324021403210b3872194b9647364904260429132b4713290716063407140614063109274b0745293607276429042704232402140)) = box26397_9_gram17_run0 := by decide +kernel

private def box26397_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram17_run0.bind (run row26397Orientation.signs 10 0x21b5b2644231b46021303210b497b9a5b1655293))).map Grid.toRows)
private def box26397_9_gram17_run32 : Option (Grid 12) := box26397_9_gram17_run32Rows.map Grid.ofRows
private theorem box26397_9_gram17_run32_eq : (box26397_9_gram17_run0.bind (run row26397Orientation.signs 10 0x21b5b2644231b46021303210b497b9a5b1655293)) = box26397_9_gram17_run32 := by decide +kernel

private theorem box26397_9_gram17_run : box26397_9_gram16_left.bind (run row26397Orientation.signs 42 0x21b5b2644231b46021303210b497b9a5b1655293b083ba7380739532b9609640324021403210b3872194b9647364904260429132b4713290716063407140614063109274b0745293607276429042704232402140) = box26397_9_gram17_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0x21b5b2644231b46021303210b497b9a5b1655293b083ba7380739532b9609640324021403210b3872194b9647364904260429132b4713290716063407140614063109274b0745293607276429042704232402140 box26397_9_gram17_run0_eq (box26397_9_gram17_run32_eq)

def box26397_9_gram17 : Tree 12 := .close 42 0x21b5b2644231b46021303210b497b9a5b1655293b083ba7380739532b9609640324021403210b3872194b9647364904260429132b4713290716063407140614063109274b0745293607276429042704232402140
private theorem box26397_9_gram17_checked : box26397_9_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram17_run (by decide +kernel)

private def box26397_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194))).map Grid.toRows)
private def box26397_9_gram18_run0 : Option (Grid 12) := box26397_9_gram18_run0Rows.map Grid.ofRows
private theorem box26397_9_gram18_run0_eq : (box26397_9_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194)) = box26397_9_gram18_run0 := by decide +kernel

private theorem box26397_9_gram18_run : box26397_9_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194) = box26397_9_gram18_run0 :=
  box26397_9_gram18_run0_eq

def box26397_9_gram18 : Tree 12 := .close 3 0x312021402194
private theorem box26397_9_gram18_checked : box26397_9_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram18_run (by decide +kernel)

def box26397_9_gram16 : Tree 12 := .split 6 0x709491649042967492747642 2 4 (-85989984382161) box26397_9_gram17 box26397_9_gram18
private theorem box26397_9_gram16_checked : box26397_9_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram16_run box26397_9_gram16_left_eq box26397_9_gram16_right_eq box26397_9_gram17_checked box26397_9_gram18_checked

def box26397_9_gram14 : Tree 12 := .split 0 0x0 4 7 (-138420428953119) box26397_9_gram15 box26397_9_gram16
private theorem box26397_9_gram14_checked : box26397_9_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram14_run box26397_9_gram14_left_eq box26397_9_gram14_right_eq box26397_9_gram15_checked box26397_9_gram16_checked

private def box26397_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642))).map Grid.toRows)
private def box26397_9_gram19_run0 : Option (Grid 12) := box26397_9_gram19_run0Rows.map Grid.ofRows
private theorem box26397_9_gram19_run0_eq : (box26397_9_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642)) = box26397_9_gram19_run0 := by decide +kernel

private theorem box26397_9_gram19_run : box26397_9_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642) = box26397_9_gram19_run0 :=
  box26397_9_gram19_run0_eq

private def box26397_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram19_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box26397_9_gram19_left : Option (Grid 12) := box26397_9_gram19_leftRows.map Grid.ofRows
private theorem box26397_9_gram19_left_eq : splitChild? row26397Orientation.signs box26397_9_gram19_run0 0 0 4 7 (-138420428953119) false = box26397_9_gram19_left := by decide +kernel

private def box26397_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram19_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box26397_9_gram19_right : Option (Grid 12) := box26397_9_gram19_rightRows.map Grid.ofRows
private theorem box26397_9_gram19_right_eq : splitChild? row26397Orientation.signs box26397_9_gram19_run0 0 0 4 7 (-138420428953119) true = box26397_9_gram19_right := by decide +kernel

private def box26397_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642))).map Grid.toRows)
private def box26397_9_gram20_run0 : Option (Grid 12) := box26397_9_gram20_run0Rows.map Grid.ofRows
private theorem box26397_9_gram20_run0_eq : (box26397_9_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642)) = box26397_9_gram20_run0 := by decide +kernel

private theorem box26397_9_gram20_run : box26397_9_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642) = box26397_9_gram20_run0 :=
  box26397_9_gram20_run0_eq

def box26397_9_gram20 : Tree 12 := .close 11 0x90749062904270427094609496749274907270627642
private theorem box26397_9_gram20_checked : box26397_9_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram20_run (by decide +kernel)

private def box26397_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram19_right.bind (run row26397Orientation.signs 7 0x7240742070949062609496749274))).map Grid.toRows)
private def box26397_9_gram21_run0 : Option (Grid 12) := box26397_9_gram21_run0Rows.map Grid.ofRows
private theorem box26397_9_gram21_run0_eq : (box26397_9_gram19_right.bind (run row26397Orientation.signs 7 0x7240742070949062609496749274)) = box26397_9_gram21_run0 := by decide +kernel

private theorem box26397_9_gram21_run : box26397_9_gram19_right.bind (run row26397Orientation.signs 7 0x7240742070949062609496749274) = box26397_9_gram21_run0 :=
  box26397_9_gram21_run0_eq

def box26397_9_gram21 : Tree 12 := .close 7 0x7240742070949062609496749274
private theorem box26397_9_gram21_checked : box26397_9_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram21_run (by decide +kernel)

def box26397_9_gram19 : Tree 12 := .split 5 0x96409042927470627642 4 7 (-138420428953119) box26397_9_gram20 box26397_9_gram21
private theorem box26397_9_gram19_checked : box26397_9_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram19_run box26397_9_gram19_left_eq box26397_9_gram19_right_eq box26397_9_gram20_checked box26397_9_gram21_checked

def box26397_9_gram13 : Tree 12 := .split 0 0x0 2 4 (-65099125208745) box26397_9_gram14 box26397_9_gram19
private theorem box26397_9_gram13_checked : box26397_9_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram13_run box26397_9_gram13_left_eq box26397_9_gram13_right_eq box26397_9_gram14_checked box26397_9_gram19_checked

def box26397_9_gram11 : Tree 12 := .split 0 0x0 4 7 (-161441033371360) box26397_9_gram12 box26397_9_gram13
private theorem box26397_9_gram11_checked : box26397_9_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram11_run box26397_9_gram11_left_eq box26397_9_gram11_right_eq box26397_9_gram12_checked box26397_9_gram13_checked

def box26397_9_gram1 : Tree 12 := .split 1 0xa784 2 4 (-106880843555576) box26397_9_gram2 box26397_9_gram11
theorem box26397_9_gram1_checked : box26397_9_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram1_run box26397_9_gram1_left_eq box26397_9_gram1_right_eq box26397_9_gram2_checked box26397_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
