module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30208_2_start : Option (Grid 12) := box30208_2_startRows.map Grid.ofRows
private theorem box30208_2_start_eq : (some (angleStart row30208Pattern row30208Cuts (204526754952379, 204896190859312))) = box30208_2_start := by decide +kernel

private def box30208_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_start.bind (run row30208Orientation.signs 26 0xba877683807387baba8787ba75baba8787baba8787ba75a885b7ba8771b582a587ba75a885b7ba8787ba75a8ba856194a68393b1))).map Grid.toRows)
private def box30208_2_gram0_run0 : Option (Grid 12) := box30208_2_gram0_run0Rows.map Grid.ofRows
private theorem box30208_2_gram0_run0_eq : (box30208_2_start.bind (run row30208Orientation.signs 26 0xba877683807387baba8787ba75baba8787baba8787ba75a885b7ba8771b582a587ba75a885b7ba8787ba75a8ba856194a68393b1)) = box30208_2_gram0_run0 := by decide +kernel

private theorem box30208_2_gram0_run : box30208_2_start.bind (run row30208Orientation.signs 26 0xba877683807387baba8787ba75baba8787baba8787ba75a885b7ba8771b582a587ba75a885b7ba8787ba75a8ba856194a68393b1) = box30208_2_gram0_run0 :=
  box30208_2_gram0_run0_eq

private def box30208_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram0_run0 0 0 8 9 (114280403035254) false).map Grid.toRows)
private def box30208_2_gram0_left : Option (Grid 12) := box30208_2_gram0_leftRows.map Grid.ofRows
private theorem box30208_2_gram0_left_eq : splitChild? row30208Orientation.signs box30208_2_gram0_run0 0 0 8 9 (114280403035254) false = box30208_2_gram0_left := by decide +kernel

private def box30208_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram0_run0 0 0 8 9 (114280403035254) true).map Grid.toRows)
private def box30208_2_gram0_right : Option (Grid 12) := box30208_2_gram0_rightRows.map Grid.ofRows
private theorem box30208_2_gram0_right_eq : splitChild? row30208Orientation.signs box30208_2_gram0_run0 0 0 8 9 (114280403035254) true = box30208_2_gram0_right := by decide +kernel

private def box30208_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram0_left.bind (run row30208Orientation.signs 12 0x21baa198a697618498ba81b9a9b882b5b2a585948194a984))).map Grid.toRows)
private def box30208_2_gram1_run0 : Option (Grid 12) := box30208_2_gram1_run0Rows.map Grid.ofRows
private theorem box30208_2_gram1_run0_eq : (box30208_2_gram0_left.bind (run row30208Orientation.signs 12 0x21baa198a697618498ba81b9a9b882b5b2a585948194a984)) = box30208_2_gram1_run0 := by decide +kernel

private theorem box30208_2_gram1_run : box30208_2_gram0_left.bind (run row30208Orientation.signs 12 0x21baa198a697618498ba81b9a9b882b5b2a585948194a984) = box30208_2_gram1_run0 :=
  box30208_2_gram1_run0_eq

private def box30208_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram1_run0 0 0 3 9 (-101297902790810) false).map Grid.toRows)
private def box30208_2_gram1_left : Option (Grid 12) := box30208_2_gram1_leftRows.map Grid.ofRows
private theorem box30208_2_gram1_left_eq : splitChild? row30208Orientation.signs box30208_2_gram1_run0 0 0 3 9 (-101297902790810) false = box30208_2_gram1_left := by decide +kernel

private def box30208_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram1_run0 0 0 3 9 (-101297902790810) true).map Grid.toRows)
private def box30208_2_gram1_right : Option (Grid 12) := box30208_2_gram1_rightRows.map Grid.ofRows
private theorem box30208_2_gram1_right_eq : splitChild? row30208Orientation.signs box30208_2_gram1_run0 0 0 3 9 (-101297902790810) true = box30208_2_gram1_right := by decide +kernel

private def box30208_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram1_left.bind (run row30208Orientation.signs 32 0x9261923131b061302130312032ba31ba21b9a3b7ba8787b3b2a3b083b0739263b3a2603293b1b39132ba31ba3296b39192a882a682b5b2a382a3321032ba31baa397b391))).map Grid.toRows)
private def box30208_2_gram2_run0 : Option (Grid 12) := box30208_2_gram2_run0Rows.map Grid.ofRows
private theorem box30208_2_gram2_run0_eq : (box30208_2_gram1_left.bind (run row30208Orientation.signs 32 0x9261923131b061302130312032ba31ba21b9a3b7ba8787b3b2a3b083b0739263b3a2603293b1b39132ba31ba3296b39192a882a682b5b2a382a3321032ba31baa397b391)) = box30208_2_gram2_run0 := by decide +kernel

private def box30208_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram2_run0.bind (run row30208Orientation.signs 2 0x92619231))).map Grid.toRows)
private def box30208_2_gram2_run32 : Option (Grid 12) := box30208_2_gram2_run32Rows.map Grid.ofRows
private theorem box30208_2_gram2_run32_eq : (box30208_2_gram2_run0.bind (run row30208Orientation.signs 2 0x92619231)) = box30208_2_gram2_run32 := by decide +kernel

private theorem box30208_2_gram2_run : box30208_2_gram1_left.bind (run row30208Orientation.signs 34 0x9261923131b061302130312032ba31ba21b9a3b7ba8787b3b2a3b083b0739263b3a2603293b1b39132ba31ba3296b39192a882a682b5b2a382a3321032ba31baa397b391) = box30208_2_gram2_run32 :=
  run_from_eq row30208Orientation.signs 32 2 0x9261923131b061302130312032ba31ba21b9a3b7ba8787b3b2a3b083b0739263b3a2603293b1b39132ba31ba3296b39192a882a682b5b2a382a3321032ba31baa397b391 box30208_2_gram2_run0_eq (box30208_2_gram2_run32_eq)

def box30208_2_gram2 : Tree 12 := .close 34 0x9261923131b061302130312032ba31ba21b9a3b7ba8787b3b2a3b083b0739263b3a2603293b1b39132ba31ba3296b39192a882a682b5b2a382a3321032ba31baa397b391
private theorem box30208_2_gram2_checked : box30208_2_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_2_gram2_run (by decide +kernel)

private theorem box30208_2_gram3_run : box30208_2_gram1_right.bind (run row30208Orientation.signs 0 0x0) = box30208_2_gram1_right :=
  run_from_zero row30208Orientation.signs 0 box30208_2_gram1_right

private def box30208_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram1_right 0 0 3 9 (-58525716357348) false).map Grid.toRows)
private def box30208_2_gram3_left : Option (Grid 12) := box30208_2_gram3_leftRows.map Grid.ofRows
private theorem box30208_2_gram3_left_eq : splitChild? row30208Orientation.signs box30208_2_gram1_right 0 0 3 9 (-58525716357348) false = box30208_2_gram3_left := by decide +kernel

private def box30208_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram1_right 0 0 3 9 (-58525716357348) true).map Grid.toRows)
private def box30208_2_gram3_right : Option (Grid 12) := box30208_2_gram3_rightRows.map Grid.ofRows
private theorem box30208_2_gram3_right_eq : splitChild? row30208Orientation.signs box30208_2_gram1_right 0 0 3 9 (-58525716357348) true = box30208_2_gram3_right := by decide +kernel

private def box30208_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram3_left.bind (run row30208Orientation.signs 7 0x6032329692a882a6a697a3977693))).map Grid.toRows)
private def box30208_2_gram4_run0 : Option (Grid 12) := box30208_2_gram4_run0Rows.map Grid.ofRows
private theorem box30208_2_gram4_run0_eq : (box30208_2_gram3_left.bind (run row30208Orientation.signs 7 0x6032329692a882a6a697a3977693)) = box30208_2_gram4_run0 := by decide +kernel

private theorem box30208_2_gram4_run : box30208_2_gram3_left.bind (run row30208Orientation.signs 7 0x6032329692a882a6a697a3977693) = box30208_2_gram4_run0 :=
  box30208_2_gram4_run0_eq

private def box30208_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram4_run0 0 0 8 9 (77518160640406) false).map Grid.toRows)
private def box30208_2_gram4_left : Option (Grid 12) := box30208_2_gram4_leftRows.map Grid.ofRows
private theorem box30208_2_gram4_left_eq : splitChild? row30208Orientation.signs box30208_2_gram4_run0 0 0 8 9 (77518160640406) false = box30208_2_gram4_left := by decide +kernel

private def box30208_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram4_run0 0 0 8 9 (77518160640406) true).map Grid.toRows)
private def box30208_2_gram4_right : Option (Grid 12) := box30208_2_gram4_rightRows.map Grid.ofRows
private theorem box30208_2_gram4_right_eq : splitChild? row30208Orientation.signs box30208_2_gram4_run0 0 0 8 9 (77518160640406) true = box30208_2_gram4_right := by decide +kernel

private def box30208_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram4_left.bind (run row30208Orientation.signs 7 0x41baba98b498a19891a48194a984))).map Grid.toRows)
private def box30208_2_gram5_run0 : Option (Grid 12) := box30208_2_gram5_run0Rows.map Grid.ofRows
private theorem box30208_2_gram5_run0_eq : (box30208_2_gram4_left.bind (run row30208Orientation.signs 7 0x41baba98b498a19891a48194a984)) = box30208_2_gram5_run0 := by decide +kernel

private theorem box30208_2_gram5_run : box30208_2_gram4_left.bind (run row30208Orientation.signs 7 0x41baba98b498a19891a48194a984) = box30208_2_gram5_run0 :=
  box30208_2_gram5_run0_eq

def box30208_2_gram5 : Tree 12 := .close 7 0x41baba98b498a19891a48194a984
private theorem box30208_2_gram5_checked : box30208_2_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30208_2_gram5_run (by decide +kernel)

private def box30208_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram4_right.bind (run row30208Orientation.signs 32 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091a681612071ba21b7a186718661a4816490626032612021ba72963296a18671a48164807390636032612087ba74ba21ba92a8329682b5b2a5a1b4ba9492a8b498))).map Grid.toRows)
private def box30208_2_gram6_run0 : Option (Grid 12) := box30208_2_gram6_run0Rows.map Grid.ofRows
private theorem box30208_2_gram6_run0_eq : (box30208_2_gram4_right.bind (run row30208Orientation.signs 32 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091a681612071ba21b7a186718661a4816490626032612021ba72963296a18671a48164807390636032612087ba74ba21ba92a8329682b5b2a5a1b4ba9492a8b498)) = box30208_2_gram6_run0 := by decide +kernel

private def box30208_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram6_run0.bind (run row30208Orientation.signs 14 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091))).map Grid.toRows)
private def box30208_2_gram6_run32 : Option (Grid 12) := box30208_2_gram6_run32Rows.map Grid.ofRows
private theorem box30208_2_gram6_run32_eq : (box30208_2_gram6_run0.bind (run row30208Orientation.signs 14 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091)) = box30208_2_gram6_run32 := by decide +kernel

private theorem box30208_2_gram6_run : box30208_2_gram4_right.bind (run row30208Orientation.signs 46 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091a681612071ba21b7a186718661a4816490626032612021ba72963296a18671a48164807390636032612087ba74ba21ba92a8329682b5b2a5a1b4ba9492a8b498) = box30208_2_gram6_run32 :=
  run_from_eq row30208Orientation.signs 32 14 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091a681612071ba21b7a186718661a4816490626032612021ba72963296a18671a48164807390636032612087ba74ba21ba92a8329682b5b2a5a1b4ba9492a8b498 box30208_2_gram6_run0_eq (box30208_2_gram6_run32_eq)

def box30208_2_gram6 : Tree 12 := .close 46 0x50a2a0625062603265a1612021b7a69732a6a98661a4a164a0838091a681612071ba21b7a186718661a4816490626032612021ba72963296a18671a48164807390636032612087ba74ba21ba92a8329682b5b2a5a1b4ba9492a8b498
private theorem box30208_2_gram6_checked : box30208_2_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram6_run (by decide +kernel)

def box30208_2_gram4 : Tree 12 := .split 7 0x6032329692a882a6a697a3977693 8 9 (77518160640406) box30208_2_gram5 box30208_2_gram6
private theorem box30208_2_gram4_checked : box30208_2_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram4_run box30208_2_gram4_left_eq box30208_2_gram4_right_eq box30208_2_gram5_checked box30208_2_gram6_checked

private def box30208_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram3_right.bind (run row30208Orientation.signs 2 0x93767693))).map Grid.toRows)
private def box30208_2_gram7_run0 : Option (Grid 12) := box30208_2_gram7_run0Rows.map Grid.ofRows
private theorem box30208_2_gram7_run0_eq : (box30208_2_gram3_right.bind (run row30208Orientation.signs 2 0x93767693)) = box30208_2_gram7_run0 := by decide +kernel

private theorem box30208_2_gram7_run : box30208_2_gram3_right.bind (run row30208Orientation.signs 2 0x93767693) = box30208_2_gram7_run0 :=
  box30208_2_gram7_run0_eq

def box30208_2_gram7 : Tree 12 := .close 2 0x93767693
private theorem box30208_2_gram7_checked : box30208_2_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram7_run (by decide +kernel)

def box30208_2_gram3 : Tree 12 := .split 0 0x0 3 9 (-58525716357348) box30208_2_gram4 box30208_2_gram7
private theorem box30208_2_gram3_checked : box30208_2_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30208_2_gram3_run box30208_2_gram3_left_eq box30208_2_gram3_right_eq box30208_2_gram4_checked box30208_2_gram7_checked

def box30208_2_gram1 : Tree 12 := .split 12 0x21baa198a697618498ba81b9a9b882b5b2a585948194a984 3 9 (-101297902790810) box30208_2_gram2 box30208_2_gram3
private theorem box30208_2_gram1_checked : box30208_2_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram1_run box30208_2_gram1_left_eq box30208_2_gram1_right_eq box30208_2_gram2_checked box30208_2_gram3_checked

private def box30208_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram0_right.bind (run row30208Orientation.signs 2 0xa1b5b2a5))).map Grid.toRows)
private def box30208_2_gram8_run0 : Option (Grid 12) := box30208_2_gram8_run0Rows.map Grid.ofRows
private theorem box30208_2_gram8_run0_eq : (box30208_2_gram0_right.bind (run row30208Orientation.signs 2 0xa1b5b2a5)) = box30208_2_gram8_run0 := by decide +kernel

private theorem box30208_2_gram8_run : box30208_2_gram0_right.bind (run row30208Orientation.signs 2 0xa1b5b2a5) = box30208_2_gram8_run0 :=
  box30208_2_gram8_run0_eq

private def box30208_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram8_run0 0 0 3 9 (-75980265042911) false).map Grid.toRows)
private def box30208_2_gram8_left : Option (Grid 12) := box30208_2_gram8_leftRows.map Grid.ofRows
private theorem box30208_2_gram8_left_eq : splitChild? row30208Orientation.signs box30208_2_gram8_run0 0 0 3 9 (-75980265042911) false = box30208_2_gram8_left := by decide +kernel

private def box30208_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram8_run0 0 0 3 9 (-75980265042911) true).map Grid.toRows)
private def box30208_2_gram8_right : Option (Grid 12) := box30208_2_gram8_rightRows.map Grid.ofRows
private theorem box30208_2_gram8_right_eq : splitChild? row30208Orientation.signs box30208_2_gram8_run0 0 0 3 9 (-75980265042911) true = box30208_2_gram8_right := by decide +kernel

private theorem box30208_2_gram9_run : box30208_2_gram8_left.bind (run row30208Orientation.signs 0 0x0) = box30208_2_gram8_left :=
  run_from_zero row30208Orientation.signs 0 box30208_2_gram8_left

private def box30208_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram8_left 0 0 8 9 (156102050026041) false).map Grid.toRows)
private def box30208_2_gram9_left : Option (Grid 12) := box30208_2_gram9_leftRows.map Grid.ofRows
private theorem box30208_2_gram9_left_eq : splitChild? row30208Orientation.signs box30208_2_gram8_left 0 0 8 9 (156102050026041) false = box30208_2_gram9_left := by decide +kernel

private def box30208_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram8_left 0 0 8 9 (156102050026041) true).map Grid.toRows)
private def box30208_2_gram9_right : Option (Grid 12) := box30208_2_gram9_rightRows.map Grid.ofRows
private theorem box30208_2_gram9_right_eq : splitChild? row30208Orientation.signs box30208_2_gram8_left 0 0 8 9 (156102050026041) true = box30208_2_gram9_right := by decide +kernel

private theorem box30208_2_gram10_run : box30208_2_gram9_left.bind (run row30208Orientation.signs 0 0x0) = box30208_2_gram9_left :=
  run_from_zero row30208Orientation.signs 0 box30208_2_gram9_left

private def box30208_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram9_left 0 0 3 9 (-106093632602424) false).map Grid.toRows)
private def box30208_2_gram10_left : Option (Grid 12) := box30208_2_gram10_leftRows.map Grid.ofRows
private theorem box30208_2_gram10_left_eq : splitChild? row30208Orientation.signs box30208_2_gram9_left 0 0 3 9 (-106093632602424) false = box30208_2_gram10_left := by decide +kernel

private def box30208_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram9_left 0 0 3 9 (-106093632602424) true).map Grid.toRows)
private def box30208_2_gram10_right : Option (Grid 12) := box30208_2_gram10_rightRows.map Grid.ofRows
private theorem box30208_2_gram10_right_eq : splitChild? row30208Orientation.signs box30208_2_gram9_left 0 0 3 9 (-106093632602424) true = box30208_2_gram10_right := by decide +kernel

private def box30208_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram10_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_2_gram11_run0 : Option (Grid 12) := box30208_2_gram11_run0Rows.map Grid.ofRows
private theorem box30208_2_gram11_run0_eq : (box30208_2_gram10_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_2_gram11_run0 := by decide +kernel

private theorem box30208_2_gram11_run : box30208_2_gram10_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_2_gram11_run0 :=
  box30208_2_gram11_run0_eq

def box30208_2_gram11 : Tree 12 := .close 1 0x9083
private theorem box30208_2_gram11_checked : box30208_2_gram11.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box30208_2_gram11_run (by decide +kernel)

private def box30208_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram10_right.bind (run row30208Orientation.signs 1 0x6087))).map Grid.toRows)
private def box30208_2_gram12_run0 : Option (Grid 12) := box30208_2_gram12_run0Rows.map Grid.ofRows
private theorem box30208_2_gram12_run0_eq : (box30208_2_gram10_right.bind (run row30208Orientation.signs 1 0x6087)) = box30208_2_gram12_run0 := by decide +kernel

private theorem box30208_2_gram12_run : box30208_2_gram10_right.bind (run row30208Orientation.signs 1 0x6087) = box30208_2_gram12_run0 :=
  box30208_2_gram12_run0_eq

private def box30208_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram12_run0 0 0 8 9 (135191226530647) false).map Grid.toRows)
private def box30208_2_gram12_left : Option (Grid 12) := box30208_2_gram12_leftRows.map Grid.ofRows
private theorem box30208_2_gram12_left_eq : splitChild? row30208Orientation.signs box30208_2_gram12_run0 0 0 8 9 (135191226530647) false = box30208_2_gram12_left := by decide +kernel

private def box30208_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram12_run0 0 0 8 9 (135191226530647) true).map Grid.toRows)
private def box30208_2_gram12_right : Option (Grid 12) := box30208_2_gram12_rightRows.map Grid.ofRows
private theorem box30208_2_gram12_right_eq : splitChild? row30208Orientation.signs box30208_2_gram12_run0 0 0 8 9 (135191226530647) true = box30208_2_gram12_right := by decide +kernel

private def box30208_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram12_left.bind (run row30208Orientation.signs 5 0x81b9b498a697a397a984))).map Grid.toRows)
private def box30208_2_gram13_run0 : Option (Grid 12) := box30208_2_gram13_run0Rows.map Grid.ofRows
private theorem box30208_2_gram13_run0_eq : (box30208_2_gram12_left.bind (run row30208Orientation.signs 5 0x81b9b498a697a397a984)) = box30208_2_gram13_run0 := by decide +kernel

private theorem box30208_2_gram13_run : box30208_2_gram12_left.bind (run row30208Orientation.signs 5 0x81b9b498a697a397a984) = box30208_2_gram13_run0 :=
  box30208_2_gram13_run0_eq

private def box30208_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram13_run0 0 0 3 9 (-91036948822668) false).map Grid.toRows)
private def box30208_2_gram13_left : Option (Grid 12) := box30208_2_gram13_leftRows.map Grid.ofRows
private theorem box30208_2_gram13_left_eq : splitChild? row30208Orientation.signs box30208_2_gram13_run0 0 0 3 9 (-91036948822668) false = box30208_2_gram13_left := by decide +kernel

private def box30208_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram13_run0 0 0 3 9 (-91036948822668) true).map Grid.toRows)
private def box30208_2_gram13_right : Option (Grid 12) := box30208_2_gram13_rightRows.map Grid.ofRows
private theorem box30208_2_gram13_right_eq : splitChild? row30208Orientation.signs box30208_2_gram13_run0 0 0 3 9 (-91036948822668) true = box30208_2_gram13_right := by decide +kernel

private def box30208_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram13_left.bind (run row30208Orientation.signs 17 0x936131906130312032ba31ba21ba61b9b398a397ba87b68760878793769390839063))).map Grid.toRows)
private def box30208_2_gram14_run0 : Option (Grid 12) := box30208_2_gram14_run0Rows.map Grid.ofRows
private theorem box30208_2_gram14_run0_eq : (box30208_2_gram13_left.bind (run row30208Orientation.signs 17 0x936131906130312032ba31ba21ba61b9b398a397ba87b68760878793769390839063)) = box30208_2_gram14_run0 := by decide +kernel

private theorem box30208_2_gram14_run : box30208_2_gram13_left.bind (run row30208Orientation.signs 17 0x936131906130312032ba31ba21ba61b9b398a397ba87b68760878793769390839063) = box30208_2_gram14_run0 :=
  box30208_2_gram14_run0_eq

def box30208_2_gram14 : Tree 12 := .close 17 0x936131906130312032ba31ba21ba61b9b398a397ba87b68760878793769390839063
private theorem box30208_2_gram14_checked : box30208_2_gram14.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box30208_2_gram14_run (by decide +kernel)

private def box30208_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram13_right.bind (run row30208Orientation.signs 32 0xa641612021b7a697a186718661a48164a9326032a6b1b6919230612021b772963296928671a461a4608782a6a18690637063612074ba21ba74b8a697ba87a68760878793769380939063))).map Grid.toRows)
private def box30208_2_gram15_run0 : Option (Grid 12) := box30208_2_gram15_run0Rows.map Grid.ofRows
private theorem box30208_2_gram15_run0_eq : (box30208_2_gram13_right.bind (run row30208Orientation.signs 32 0xa641612021b7a697a186718661a48164a9326032a6b1b6919230612021b772963296928671a461a4608782a6a18690637063612074ba21ba74b8a697ba87a68760878793769380939063)) = box30208_2_gram15_run0 := by decide +kernel

private def box30208_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram15_run0.bind (run row30208Orientation.signs 5 0xa641612021b7a697a186))).map Grid.toRows)
private def box30208_2_gram15_run32 : Option (Grid 12) := box30208_2_gram15_run32Rows.map Grid.ofRows
private theorem box30208_2_gram15_run32_eq : (box30208_2_gram15_run0.bind (run row30208Orientation.signs 5 0xa641612021b7a697a186)) = box30208_2_gram15_run32 := by decide +kernel

private theorem box30208_2_gram15_run : box30208_2_gram13_right.bind (run row30208Orientation.signs 37 0xa641612021b7a697a186718661a48164a9326032a6b1b6919230612021b772963296928671a461a4608782a6a18690637063612074ba21ba74b8a697ba87a68760878793769380939063) = box30208_2_gram15_run32 :=
  run_from_eq row30208Orientation.signs 32 5 0xa641612021b7a697a186718661a48164a9326032a6b1b6919230612021b772963296928671a461a4608782a6a18690637063612074ba21ba74b8a697ba87a68760878793769380939063 box30208_2_gram15_run0_eq (box30208_2_gram15_run32_eq)

def box30208_2_gram15 : Tree 12 := .close 37 0xa641612021b7a697a186718661a48164a9326032a6b1b6919230612021b772963296928671a461a4608782a6a18690637063612074ba21ba74b8a697ba87a68760878793769380939063
private theorem box30208_2_gram15_checked : box30208_2_gram15.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram15_run (by decide +kernel)

def box30208_2_gram13 : Tree 12 := .split 5 0x81b9b498a697a397a984 3 9 (-91036948822668) box30208_2_gram14 box30208_2_gram15
private theorem box30208_2_gram13_checked : box30208_2_gram13.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram13_run box30208_2_gram13_left_eq box30208_2_gram13_right_eq box30208_2_gram14_checked box30208_2_gram15_checked

private def box30208_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram12_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_2_gram16_run0 : Option (Grid 12) := box30208_2_gram16_run0Rows.map Grid.ofRows
private theorem box30208_2_gram16_run0_eq : (box30208_2_gram12_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_2_gram16_run0 := by decide +kernel

private theorem box30208_2_gram16_run : box30208_2_gram12_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_2_gram16_run0 :=
  box30208_2_gram16_run0_eq

def box30208_2_gram16 : Tree 12 := .close 1 0x9083
private theorem box30208_2_gram16_checked : box30208_2_gram16.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram16_run (by decide +kernel)

def box30208_2_gram12 : Tree 12 := .split 1 0x6087 8 9 (135191226530647) box30208_2_gram13 box30208_2_gram16
private theorem box30208_2_gram12_checked : box30208_2_gram12.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box30208_2_gram12_run box30208_2_gram12_left_eq box30208_2_gram12_right_eq box30208_2_gram13_checked box30208_2_gram16_checked

def box30208_2_gram10 : Tree 12 := .split 0 0x0 3 9 (-106093632602424) box30208_2_gram11 box30208_2_gram12
private theorem box30208_2_gram10_checked : box30208_2_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram10_run box30208_2_gram10_left_eq box30208_2_gram10_right_eq box30208_2_gram11_checked box30208_2_gram12_checked

private def box30208_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram9_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_2_gram17_run0 : Option (Grid 12) := box30208_2_gram17_run0Rows.map Grid.ofRows
private theorem box30208_2_gram17_run0_eq : (box30208_2_gram9_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_2_gram17_run0 := by decide +kernel

private theorem box30208_2_gram17_run : box30208_2_gram9_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_2_gram17_run0 :=
  box30208_2_gram17_run0_eq

def box30208_2_gram17 : Tree 12 := .close 1 0x9083
private theorem box30208_2_gram17_checked : box30208_2_gram17.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram17_run (by decide +kernel)

def box30208_2_gram9 : Tree 12 := .split 0 0x0 8 9 (156102050026041) box30208_2_gram10 box30208_2_gram17
private theorem box30208_2_gram9_checked : box30208_2_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram9_run box30208_2_gram9_left_eq box30208_2_gram9_right_eq box30208_2_gram10_checked box30208_2_gram17_checked

private def box30208_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram8_right.bind (run row30208Orientation.signs 1 0x7693))).map Grid.toRows)
private def box30208_2_gram18_run0 : Option (Grid 12) := box30208_2_gram18_run0Rows.map Grid.ofRows
private theorem box30208_2_gram18_run0_eq : (box30208_2_gram8_right.bind (run row30208Orientation.signs 1 0x7693)) = box30208_2_gram18_run0 := by decide +kernel

private theorem box30208_2_gram18_run : box30208_2_gram8_right.bind (run row30208Orientation.signs 1 0x7693) = box30208_2_gram18_run0 :=
  box30208_2_gram18_run0_eq

private def box30208_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram18_run0 0 0 8 9 (159588296947283) false).map Grid.toRows)
private def box30208_2_gram18_left : Option (Grid 12) := box30208_2_gram18_leftRows.map Grid.ofRows
private theorem box30208_2_gram18_left_eq : splitChild? row30208Orientation.signs box30208_2_gram18_run0 0 0 8 9 (159588296947283) false = box30208_2_gram18_left := by decide +kernel

private def box30208_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram18_run0 0 0 8 9 (159588296947283) true).map Grid.toRows)
private def box30208_2_gram18_right : Option (Grid 12) := box30208_2_gram18_rightRows.map Grid.ofRows
private theorem box30208_2_gram18_right_eq : splitChild? row30208Orientation.signs box30208_2_gram18_run0 0 0 8 9 (159588296947283) true = box30208_2_gram18_right := by decide +kernel

private theorem box30208_2_gram19_run : box30208_2_gram18_left.bind (run row30208Orientation.signs 0 0x0) = box30208_2_gram18_left :=
  run_from_zero row30208Orientation.signs 0 box30208_2_gram18_left

private def box30208_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram18_left 0 0 3 9 (-48712846890388) false).map Grid.toRows)
private def box30208_2_gram19_left : Option (Grid 12) := box30208_2_gram19_leftRows.map Grid.ofRows
private theorem box30208_2_gram19_left_eq : splitChild? row30208Orientation.signs box30208_2_gram18_left 0 0 3 9 (-48712846890388) false = box30208_2_gram19_left := by decide +kernel

private def box30208_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram18_left 0 0 3 9 (-48712846890388) true).map Grid.toRows)
private def box30208_2_gram19_right : Option (Grid 12) := box30208_2_gram19_rightRows.map Grid.ofRows
private theorem box30208_2_gram19_right_eq : splitChild? row30208Orientation.signs box30208_2_gram18_left 0 0 3 9 (-48712846890388) true = box30208_2_gram19_right := by decide +kernel

private def box30208_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram19_left.bind (run row30208Orientation.signs 1 0x7693))).map Grid.toRows)
private def box30208_2_gram20_run0 : Option (Grid 12) := box30208_2_gram20_run0Rows.map Grid.ofRows
private theorem box30208_2_gram20_run0_eq : (box30208_2_gram19_left.bind (run row30208Orientation.signs 1 0x7693)) = box30208_2_gram20_run0 := by decide +kernel

private theorem box30208_2_gram20_run : box30208_2_gram19_left.bind (run row30208Orientation.signs 1 0x7693) = box30208_2_gram20_run0 :=
  box30208_2_gram20_run0_eq

private def box30208_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram20_run0 0 0 8 9 (136934349991268) false).map Grid.toRows)
private def box30208_2_gram20_left : Option (Grid 12) := box30208_2_gram20_leftRows.map Grid.ofRows
private theorem box30208_2_gram20_left_eq : splitChild? row30208Orientation.signs box30208_2_gram20_run0 0 0 8 9 (136934349991268) false = box30208_2_gram20_left := by decide +kernel

private def box30208_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram20_run0 0 0 8 9 (136934349991268) true).map Grid.toRows)
private def box30208_2_gram20_right : Option (Grid 12) := box30208_2_gram20_rightRows.map Grid.ofRows
private theorem box30208_2_gram20_right_eq : splitChild? row30208Orientation.signs box30208_2_gram20_run0 0 0 8 9 (136934349991268) true = box30208_2_gram20_right := by decide +kernel

private def box30208_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram20_left.bind (run row30208Orientation.signs 8 0x928682a6a69771a5a1b4a9b8b498a984))).map Grid.toRows)
private def box30208_2_gram21_run0 : Option (Grid 12) := box30208_2_gram21_run0Rows.map Grid.ofRows
private theorem box30208_2_gram21_run0_eq : (box30208_2_gram20_left.bind (run row30208Orientation.signs 8 0x928682a6a69771a5a1b4a9b8b498a984)) = box30208_2_gram21_run0 := by decide +kernel

private theorem box30208_2_gram21_run : box30208_2_gram20_left.bind (run row30208Orientation.signs 8 0x928682a6a69771a5a1b4a9b8b498a984) = box30208_2_gram21_run0 :=
  box30208_2_gram21_run0_eq

private def box30208_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram21_run0 0 0 3 9 (-62346555966650) false).map Grid.toRows)
private def box30208_2_gram21_left : Option (Grid 12) := box30208_2_gram21_leftRows.map Grid.ofRows
private theorem box30208_2_gram21_left_eq : splitChild? row30208Orientation.signs box30208_2_gram21_run0 0 0 3 9 (-62346555966650) false = box30208_2_gram21_left := by decide +kernel

private def box30208_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_2_gram21_run0 0 0 3 9 (-62346555966650) true).map Grid.toRows)
private def box30208_2_gram21_right : Option (Grid 12) := box30208_2_gram21_rightRows.map Grid.ofRows
private theorem box30208_2_gram21_right_eq : splitChild? row30208Orientation.signs box30208_2_gram21_run0 0 0 3 9 (-62346555966650) true = box30208_2_gram21_right := by decide +kernel

private def box30208_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram21_left.bind (run row30208Orientation.signs 32 0x613031ba3196a376a641612021b7319771a461a460327491a681712032969286a18671868164612021b782a671a461a4603274ba74b8b398a697ba87a3877296329687937693))).map Grid.toRows)
private def box30208_2_gram22_run0 : Option (Grid 12) := box30208_2_gram22_run0Rows.map Grid.ofRows
private theorem box30208_2_gram22_run0_eq : (box30208_2_gram21_left.bind (run row30208Orientation.signs 32 0x613031ba3196a376a641612021b7319771a461a460327491a681712032969286a18671868164612021b782a671a461a4603274ba74b8b398a697ba87a3877296329687937693)) = box30208_2_gram22_run0 := by decide +kernel

private def box30208_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram22_run0.bind (run row30208Orientation.signs 3 0x613031ba3196))).map Grid.toRows)
private def box30208_2_gram22_run32 : Option (Grid 12) := box30208_2_gram22_run32Rows.map Grid.ofRows
private theorem box30208_2_gram22_run32_eq : (box30208_2_gram22_run0.bind (run row30208Orientation.signs 3 0x613031ba3196)) = box30208_2_gram22_run32 := by decide +kernel

private theorem box30208_2_gram22_run : box30208_2_gram21_left.bind (run row30208Orientation.signs 35 0x613031ba3196a376a641612021b7319771a461a460327491a681712032969286a18671868164612021b782a671a461a4603274ba74b8b398a697ba87a3877296329687937693) = box30208_2_gram22_run32 :=
  run_from_eq row30208Orientation.signs 32 3 0x613031ba3196a376a641612021b7319771a461a460327491a681712032969286a18671868164612021b782a671a461a4603274ba74b8b398a697ba87a3877296329687937693 box30208_2_gram22_run0_eq (box30208_2_gram22_run32_eq)

def box30208_2_gram22 : Tree 12 := .close 35 0x613031ba3196a376a641612021b7319771a461a460327491a681712032969286a18671868164612021b782a671a461a4603274ba74b8b398a697ba87a3877296329687937693
private theorem box30208_2_gram22_checked : box30208_2_gram22.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box30208_2_gram22_run (by decide +kernel)

private def box30208_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram21_right.bind (run row30208Orientation.signs 28 0x7320721032103197937671a474912170712021b7b2a7a197ba87729671a48793769374919230712074b821b7729632969376879376939073))).map Grid.toRows)
private def box30208_2_gram23_run0 : Option (Grid 12) := box30208_2_gram23_run0Rows.map Grid.ofRows
private theorem box30208_2_gram23_run0_eq : (box30208_2_gram21_right.bind (run row30208Orientation.signs 28 0x7320721032103197937671a474912170712021b7b2a7a197ba87729671a48793769374919230712074b821b7729632969376879376939073)) = box30208_2_gram23_run0 := by decide +kernel

private theorem box30208_2_gram23_run : box30208_2_gram21_right.bind (run row30208Orientation.signs 28 0x7320721032103197937671a474912170712021b7b2a7a197ba87729671a48793769374919230712074b821b7729632969376879376939073) = box30208_2_gram23_run0 :=
  box30208_2_gram23_run0_eq

def box30208_2_gram23 : Tree 12 := .close 28 0x7320721032103197937671a474912170712021b7b2a7a197ba87729671a48793769374919230712074b821b7729632969376879376939073
private theorem box30208_2_gram23_checked : box30208_2_gram23.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram23_run (by decide +kernel)

def box30208_2_gram21 : Tree 12 := .split 8 0x928682a6a69771a5a1b4a9b8b498a984 3 9 (-62346555966650) box30208_2_gram22 box30208_2_gram23
private theorem box30208_2_gram21_checked : box30208_2_gram21.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram21_run box30208_2_gram21_left_eq box30208_2_gram21_right_eq box30208_2_gram22_checked box30208_2_gram23_checked

private def box30208_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram20_right.bind (run row30208Orientation.signs 32 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184a083b062a6b1b691612021ba81b9b2a8a687608782a6a18682b5b2a561a4a89491848073612085ba21ba74b981b974b8b498a697a397ba87a987b68760878793))).map Grid.toRows)
private def box30208_2_gram24_run0 : Option (Grid 12) := box30208_2_gram24_run0Rows.map Grid.ofRows
private theorem box30208_2_gram24_run0_eq : (box30208_2_gram20_right.bind (run row30208Orientation.signs 32 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184a083b062a6b1b691612021ba81b9b2a8a687608782a6a18682b5b2a561a4a89491848073612085ba21ba74b981b974b8b498a697a397ba87a987b68760878793)) = box30208_2_gram24_run0 := by decide +kernel

private def box30208_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram24_run0.bind (run row30208Orientation.signs 22 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184))).map Grid.toRows)
private def box30208_2_gram24_run32 : Option (Grid 12) := box30208_2_gram24_run32Rows.map Grid.ofRows
private theorem box30208_2_gram24_run32_eq : (box30208_2_gram24_run0.bind (run row30208Orientation.signs 22 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184)) = box30208_2_gram24_run32 := by decide +kernel

private theorem box30208_2_gram24_run : box30208_2_gram20_right.bind (run row30208Orientation.signs 54 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184a083b062a6b1b691612021ba81b9b2a8a687608782a6a18682b5b2a561a4a89491848073612085ba21ba74b981b974b8b498a697a397ba87a987b68760878793) = box30208_2_gram24_run32 :=
  run_from_eq row30208Orientation.signs 32 22 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184a083b062a6b1b691612021ba81b9b2a8a687608782a6a18682b5b2a561a4a89491848073612085ba21ba74b981b974b8b498a697a397ba87a987b68760878793 box30208_2_gram24_run0_eq (box30208_2_gram24_run32_eq)

def box30208_2_gram24 : Tree 12 := .close 54 0xa062a0b1ba71b071b051a0516021502121707120612072a821b7b087729671969286a186718671a461a49184a083b062a6b1b691612021ba81b9b2a8a687608782a6a18682b5b2a561a4a89491848073612085ba21ba74b981b974b8b498a697a397ba87a987b68760878793
private theorem box30208_2_gram24_checked : box30208_2_gram24.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram24_run (by decide +kernel)

def box30208_2_gram20 : Tree 12 := .split 1 0x7693 8 9 (136934349991268) box30208_2_gram21 box30208_2_gram24
private theorem box30208_2_gram20_checked : box30208_2_gram20.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram20_run box30208_2_gram20_left_eq box30208_2_gram20_right_eq box30208_2_gram21_checked box30208_2_gram24_checked

private def box30208_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram19_right.bind (run row30208Orientation.signs 1 0x9763))).map Grid.toRows)
private def box30208_2_gram25_run0 : Option (Grid 12) := box30208_2_gram25_run0Rows.map Grid.ofRows
private theorem box30208_2_gram25_run0_eq : (box30208_2_gram19_right.bind (run row30208Orientation.signs 1 0x9763)) = box30208_2_gram25_run0 := by decide +kernel

private theorem box30208_2_gram25_run : box30208_2_gram19_right.bind (run row30208Orientation.signs 1 0x9763) = box30208_2_gram25_run0 :=
  box30208_2_gram25_run0_eq

def box30208_2_gram25 : Tree 12 := .close 1 0x9763
private theorem box30208_2_gram25_checked : box30208_2_gram25.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram25_run (by decide +kernel)

def box30208_2_gram19 : Tree 12 := .split 0 0x0 3 9 (-48712846890388) box30208_2_gram20 box30208_2_gram25
private theorem box30208_2_gram19_checked : box30208_2_gram19.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box30208_2_gram19_run box30208_2_gram19_left_eq box30208_2_gram19_right_eq box30208_2_gram20_checked box30208_2_gram25_checked

private def box30208_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_2_gram18_right.bind (run row30208Orientation.signs 3 0x309893767698))).map Grid.toRows)
private def box30208_2_gram26_run0 : Option (Grid 12) := box30208_2_gram26_run0Rows.map Grid.ofRows
private theorem box30208_2_gram26_run0_eq : (box30208_2_gram18_right.bind (run row30208Orientation.signs 3 0x309893767698)) = box30208_2_gram26_run0 := by decide +kernel

private theorem box30208_2_gram26_run : box30208_2_gram18_right.bind (run row30208Orientation.signs 3 0x309893767698) = box30208_2_gram26_run0 :=
  box30208_2_gram26_run0_eq

def box30208_2_gram26 : Tree 12 := .close 3 0x309893767698
private theorem box30208_2_gram26_checked : box30208_2_gram26.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box30208_2_gram26_run (by decide +kernel)

def box30208_2_gram18 : Tree 12 := .split 1 0x7693 8 9 (159588296947283) box30208_2_gram19 box30208_2_gram26
private theorem box30208_2_gram18_checked : box30208_2_gram18.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box30208_2_gram18_run box30208_2_gram18_left_eq box30208_2_gram18_right_eq box30208_2_gram19_checked box30208_2_gram26_checked

def box30208_2_gram8 : Tree 12 := .split 2 0xa1b5b2a5 3 9 (-75980265042911) box30208_2_gram9 box30208_2_gram18
private theorem box30208_2_gram8_checked : box30208_2_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_2_gram8_run box30208_2_gram8_left_eq box30208_2_gram8_right_eq box30208_2_gram9_checked box30208_2_gram18_checked

def box30208_2_gram0 : Tree 12 := .split 26 0xba877683807387baba8787ba75baba8787baba8787ba75a885b7ba8771b582a587ba75a885b7ba8787ba75a8ba856194a68393b1 8 9 (114280403035254) box30208_2_gram1 box30208_2_gram8
private theorem box30208_2_gram0_checked : box30208_2_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_2_start = true :=
  Tree.checkToFrom_split_eq box30208_2_gram0_run box30208_2_gram0_left_eq box30208_2_gram0_right_eq box30208_2_gram1_checked box30208_2_gram8_checked

def box30208_2 : CoherenceTree 12 := .box box30208_2_gram0

theorem box30208_2_checked : box30208_2.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30208_2_gram0)
    box30208_2_start_eq box30208_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
