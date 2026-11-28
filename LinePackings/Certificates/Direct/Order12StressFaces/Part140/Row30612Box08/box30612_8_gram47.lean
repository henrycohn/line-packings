module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30612_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram27_right.bind (run row30612Orientation.signs 4 0x76a2a28782b9b398))).map Grid.toRows)
private def box30612_8_gram47_run0 : Option (Grid 12) := box30612_8_gram47_run0Rows.map Grid.ofRows
private theorem box30612_8_gram47_run0_eq : (box30612_8_gram27_right.bind (run row30612Orientation.signs 4 0x76a2a28782b9b398)) = box30612_8_gram47_run0 := by decide +kernel

private theorem box30612_8_gram47_run : box30612_8_gram27_right.bind (run row30612Orientation.signs 4 0x76a2a28782b9b398) = box30612_8_gram47_run0 :=
  box30612_8_gram47_run0_eq

private def box30612_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram47_run0 0 0 8 10 (-104660670382451) false).map Grid.toRows)
private def box30612_8_gram47_left : Option (Grid 12) := box30612_8_gram47_leftRows.map Grid.ofRows
private theorem box30612_8_gram47_left_eq : splitChild? row30612Orientation.signs box30612_8_gram47_run0 0 0 8 10 (-104660670382451) false = box30612_8_gram47_left := by decide +kernel

private def box30612_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram47_run0 0 0 8 10 (-104660670382451) true).map Grid.toRows)
private def box30612_8_gram47_right : Option (Grid 12) := box30612_8_gram47_rightRows.map Grid.ofRows
private theorem box30612_8_gram47_right_eq : splitChild? row30612Orientation.signs box30612_8_gram47_run0 0 0 8 10 (-104660670382451) true = box30612_8_gram47_right := by decide +kernel

private def box30612_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram47_left.bind (run row30612Orientation.signs 32 0x71a4a184816082b995b885a792a6a59681a4a163806395a263b9a287b69582b995b885a792a6a59685b995b885b995a2a28782b986a792a676a286a995b874a873a8a39885a7a287))).map Grid.toRows)
private def box30612_8_gram48_run0 : Option (Grid 12) := box30612_8_gram48_run0Rows.map Grid.ofRows
private theorem box30612_8_gram48_run0_eq : (box30612_8_gram47_left.bind (run row30612Orientation.signs 32 0x71a4a184816082b995b885a792a6a59681a4a163806395a263b9a287b69582b995b885a792a6a59685b995b885b995a2a28782b986a792a676a286a995b874a873a8a39885a7a287)) = box30612_8_gram48_run0 := by decide +kernel

private def box30612_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram48_run0.bind (run row30612Orientation.signs 4 0x71a4a184816082b9))).map Grid.toRows)
private def box30612_8_gram48_run32 : Option (Grid 12) := box30612_8_gram48_run32Rows.map Grid.ofRows
private theorem box30612_8_gram48_run32_eq : (box30612_8_gram48_run0.bind (run row30612Orientation.signs 4 0x71a4a184816082b9)) = box30612_8_gram48_run32 := by decide +kernel

private theorem box30612_8_gram48_run : box30612_8_gram47_left.bind (run row30612Orientation.signs 36 0x71a4a184816082b995b885a792a6a59681a4a163806395a263b9a287b69582b995b885a792a6a59685b995b885b995a2a28782b986a792a676a286a995b874a873a8a39885a7a287) = box30612_8_gram48_run32 :=
  run_from_eq row30612Orientation.signs 32 4 0x71a4a184816082b995b885a792a6a59681a4a163806395a263b9a287b69582b995b885a792a6a59685b995b885b995a2a28782b986a792a676a286a995b874a873a8a39885a7a287 box30612_8_gram48_run0_eq (box30612_8_gram48_run32_eq)

private def box30612_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram48_run32 0 0 8 9 (103456097360774) false).map Grid.toRows)
private def box30612_8_gram48_left : Option (Grid 12) := box30612_8_gram48_leftRows.map Grid.ofRows
private theorem box30612_8_gram48_left_eq : splitChild? row30612Orientation.signs box30612_8_gram48_run32 0 0 8 9 (103456097360774) false = box30612_8_gram48_left := by decide +kernel

private def box30612_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram48_run32 0 0 8 9 (103456097360774) true).map Grid.toRows)
private def box30612_8_gram48_right : Option (Grid 12) := box30612_8_gram48_rightRows.map Grid.ofRows
private theorem box30612_8_gram48_right_eq : splitChild? row30612Orientation.signs box30612_8_gram48_run32 0 0 8 9 (103456097360774) true = box30612_8_gram48_right := by decide +kernel

private def box30612_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram48_left.bind (run row30612Orientation.signs 32 0x718481748193918371629142423191302130321032b931b876a821b7429792a6b175917581a471a4a184b1a39083a163816371538061316053ba63b986a994a8b798b398a398a287b695))).map Grid.toRows)
private def box30612_8_gram49_run0 : Option (Grid 12) := box30612_8_gram49_run0Rows.map Grid.ofRows
private theorem box30612_8_gram49_run0_eq : (box30612_8_gram48_left.bind (run row30612Orientation.signs 32 0x718481748193918371629142423191302130321032b931b876a821b7429792a6b175917581a471a4a184b1a39083a163816371538061316053ba63b986a994a8b798b398a398a287b695)) = box30612_8_gram49_run0 := by decide +kernel

private def box30612_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram49_run0.bind (run row30612Orientation.signs 5 0x71848174819391837162))).map Grid.toRows)
private def box30612_8_gram49_run32 : Option (Grid 12) := box30612_8_gram49_run32Rows.map Grid.ofRows
private theorem box30612_8_gram49_run32_eq : (box30612_8_gram49_run0.bind (run row30612Orientation.signs 5 0x71848174819391837162)) = box30612_8_gram49_run32 := by decide +kernel

private theorem box30612_8_gram49_run : box30612_8_gram48_left.bind (run row30612Orientation.signs 37 0x718481748193918371629142423191302130321032b931b876a821b7429792a6b175917581a471a4a184b1a39083a163816371538061316053ba63b986a994a8b798b398a398a287b695) = box30612_8_gram49_run32 :=
  run_from_eq row30612Orientation.signs 32 5 0x718481748193918371629142423191302130321032b931b876a821b7429792a6b175917581a471a4a184b1a39083a163816371538061316053ba63b986a994a8b798b398a398a287b695 box30612_8_gram49_run0_eq (box30612_8_gram49_run32_eq)

def box30612_8_gram49 : Tree 12 := .close 37 0x718481748193918371629142423191302130321032b931b876a821b7429792a6b175917581a471a4a184b1a39083a163816371538061316053ba63b986a994a8b798b398a398a287b695
private theorem box30612_8_gram49_checked : box30612_8_gram49.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram49_run (by decide +kernel)

private def box30612_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram48_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_8_gram50_run0 : Option (Grid 12) := box30612_8_gram50_run0Rows.map Grid.ofRows
private theorem box30612_8_gram50_run0_eq : (box30612_8_gram48_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_8_gram50_run0 := by decide +kernel

private theorem box30612_8_gram50_run : box30612_8_gram48_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_8_gram50_run0 :=
  box30612_8_gram50_run0_eq

def box30612_8_gram50 : Tree 12 := .close 1 0xa098
private theorem box30612_8_gram50_checked : box30612_8_gram50.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram50_run (by decide +kernel)

def box30612_8_gram48 : Tree 12 := .split 36 0x71a4a184816082b995b885a792a6a59681a4a163806395a263b9a287b69582b995b885a792a6a59685b995b885b995a2a28782b986a792a676a286a995b874a873a8a39885a7a287 8 9 (103456097360774) box30612_8_gram49 box30612_8_gram50
private theorem box30612_8_gram48_checked : box30612_8_gram48.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram48_run box30612_8_gram48_left_eq box30612_8_gram48_right_eq box30612_8_gram49_checked box30612_8_gram50_checked

private def box30612_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram47_right.bind (run row30612Orientation.signs 6 0x71a4b683b7a874a873a886a7))).map Grid.toRows)
private def box30612_8_gram51_run0 : Option (Grid 12) := box30612_8_gram51_run0Rows.map Grid.ofRows
private theorem box30612_8_gram51_run0_eq : (box30612_8_gram47_right.bind (run row30612Orientation.signs 6 0x71a4b683b7a874a873a886a7)) = box30612_8_gram51_run0 := by decide +kernel

private theorem box30612_8_gram51_run : box30612_8_gram47_right.bind (run row30612Orientation.signs 6 0x71a4b683b7a874a873a886a7) = box30612_8_gram51_run0 :=
  box30612_8_gram51_run0_eq

private def box30612_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram51_run0 0 0 8 9 (103456097360774) false).map Grid.toRows)
private def box30612_8_gram51_left : Option (Grid 12) := box30612_8_gram51_leftRows.map Grid.ofRows
private theorem box30612_8_gram51_left_eq : splitChild? row30612Orientation.signs box30612_8_gram51_run0 0 0 8 9 (103456097360774) false = box30612_8_gram51_left := by decide +kernel

private def box30612_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram51_run0 0 0 8 9 (103456097360774) true).map Grid.toRows)
private def box30612_8_gram51_right : Option (Grid 12) := box30612_8_gram51_rightRows.map Grid.ofRows
private theorem box30612_8_gram51_right_eq : splitChild? row30612Orientation.signs box30612_8_gram51_run0 0 0 8 9 (103456097360774) true = box30612_8_gram51_right := by decide +kernel

private def box30612_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram51_left.bind (run row30612Orientation.signs 25 0x8160b083a163806370828061816086a7a38781a4a163806376a2316086b963b97398a287b68373b963b982b9b398a3988297))).map Grid.toRows)
private def box30612_8_gram52_run0 : Option (Grid 12) := box30612_8_gram52_run0Rows.map Grid.ofRows
private theorem box30612_8_gram52_run0_eq : (box30612_8_gram51_left.bind (run row30612Orientation.signs 25 0x8160b083a163806370828061816086a7a38781a4a163806376a2316086b963b97398a287b68373b963b982b9b398a3988297)) = box30612_8_gram52_run0 := by decide +kernel

private theorem box30612_8_gram52_run : box30612_8_gram51_left.bind (run row30612Orientation.signs 25 0x8160b083a163806370828061816086a7a38781a4a163806376a2316086b963b97398a287b68373b963b982b9b398a3988297) = box30612_8_gram52_run0 :=
  box30612_8_gram52_run0_eq

private def box30612_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram52_run0 0 0 8 10 (-99318934780391) false).map Grid.toRows)
private def box30612_8_gram52_left : Option (Grid 12) := box30612_8_gram52_leftRows.map Grid.ofRows
private theorem box30612_8_gram52_left_eq : splitChild? row30612Orientation.signs box30612_8_gram52_run0 0 0 8 10 (-99318934780391) false = box30612_8_gram52_left := by decide +kernel

private def box30612_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram52_run0 0 0 8 10 (-99318934780391) true).map Grid.toRows)
private def box30612_8_gram52_right : Option (Grid 12) := box30612_8_gram52_rightRows.map Grid.ofRows
private theorem box30612_8_gram52_right_eq : splitChild? row30612Orientation.signs box30612_8_gram52_run0 0 0 8 10 (-99318934780391) true = box30612_8_gram52_right := by decide +kernel

private def box30612_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram52_left.bind (run row30612Orientation.signs 32 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b071806171b0816082b932b931b88297429792a6b175b26581a471a47094b1a3b0839083a163806370b275628061b7a876a894a874a873a8b698a39886a7a28781a4a184))).map Grid.toRows)
private def box30612_8_gram53_run0 : Option (Grid 12) := box30612_8_gram53_run0Rows.map Grid.ofRows
private theorem box30612_8_gram53_run0_eq : (box30612_8_gram52_left.bind (run row30612Orientation.signs 32 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b071806171b0816082b932b931b88297429792a6b175b26581a471a47094b1a3b0839083a163806370b275628061b7a876a894a874a873a8b698a39886a7a28781a4a184)) = box30612_8_gram53_run0 := by decide +kernel

private def box30612_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram53_run0.bind (run row30612Orientation.signs 32 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b0718061))).map Grid.toRows)
private def box30612_8_gram53_run32 : Option (Grid 12) := box30612_8_gram53_run32Rows.map Grid.ofRows
private theorem box30612_8_gram53_run32_eq : (box30612_8_gram53_run0.bind (run row30612Orientation.signs 32 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b0718061)) = box30612_8_gram53_run32 := by decide +kernel

private def box30612_8_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram53_run32.bind (run row30612Orientation.signs 18 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a4))).map Grid.toRows)
private def box30612_8_gram53_run64 : Option (Grid 12) := box30612_8_gram53_run64Rows.map Grid.ofRows
private theorem box30612_8_gram53_run64_eq : (box30612_8_gram53_run32.bind (run row30612Orientation.signs 18 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a4)) = box30612_8_gram53_run64 := by decide +kernel

private theorem box30612_8_gram53_run : box30612_8_gram52_left.bind (run row30612Orientation.signs 82 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b071806171b0816082b932b931b88297429792a6b175b26581a471a47094b1a3b0839083a163806370b275628061b7a876a894a874a873a8b698a39886a7a28781a4a184) = box30612_8_gram53_run64 :=
  run_from_eq row30612Orientation.signs 32 50 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b071806171b0816082b932b931b88297429792a6b175b26581a471a47094b1a3b0839083a163806370b275628061b7a876a894a874a873a8b698a39886a7a28781a4a184 box30612_8_gram53_run0_eq (run_from_eq row30612Orientation.signs 32 18 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b0718061 box30612_8_gram53_run32_eq (box30612_8_gram53_run64_eq))

def box30612_8_gram53 : Tree 12 := .close 82 0x40212160614021406130421060a931b840a821b7429792a690a6a0969086b17581a471a49083a1638063a0b261526052a0b1b0715071806171b0b1707130213031b821b750b7a287a086b17581a471a47094a184b1a3b0839083a16370b29042b071806171b0816082b932b931b88297429792a6b175b26581a471a47094b1a3b0839083a163806370b275628061b7a876a894a874a873a8b698a39886a7a28781a4a184
private theorem box30612_8_gram53_checked : box30612_8_gram53.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram53_run (by decide +kernel)

private def box30612_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram52_right.bind (run row30612Orientation.signs 29 0x5431312032b954b8539885a795a692a6a2952165a5846143214354313240423032b995b854b853b843b8b4a8b4a7429785bab7a894a874a885a7))).map Grid.toRows)
private def box30612_8_gram54_run0 : Option (Grid 12) := box30612_8_gram54_run0Rows.map Grid.ofRows
private theorem box30612_8_gram54_run0_eq : (box30612_8_gram52_right.bind (run row30612Orientation.signs 29 0x5431312032b954b8539885a795a692a6a2952165a5846143214354313240423032b995b854b853b843b8b4a8b4a7429785bab7a894a874a885a7)) = box30612_8_gram54_run0 := by decide +kernel

private theorem box30612_8_gram54_run : box30612_8_gram52_right.bind (run row30612Orientation.signs 29 0x5431312032b954b8539885a795a692a6a2952165a5846143214354313240423032b995b854b853b843b8b4a8b4a7429785bab7a894a874a885a7) = box30612_8_gram54_run0 :=
  box30612_8_gram54_run0_eq

def box30612_8_gram54 : Tree 12 := .close 29 0x5431312032b954b8539885a795a692a6a2952165a5846143214354313240423032b995b854b853b843b8b4a8b4a7429785bab7a894a874a885a7
private theorem box30612_8_gram54_checked : box30612_8_gram54.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram54_run (by decide +kernel)

def box30612_8_gram52 : Tree 12 := .split 25 0x8160b083a163806370828061816086a7a38781a4a163806376a2316086b963b97398a287b68373b963b982b9b398a3988297 8 10 (-99318934780391) box30612_8_gram53 box30612_8_gram54
private theorem box30612_8_gram52_checked : box30612_8_gram52.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram52_run box30612_8_gram52_left_eq box30612_8_gram52_right_eq box30612_8_gram53_checked box30612_8_gram54_checked

private def box30612_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram51_right.bind (run row30612Orientation.signs 32 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a1639163816380637153b04253718061316086b963b931b886a74297a287b17581a471a47694a184b093b683a16381637153316053ba63b982b994a8b498b398a398))).map Grid.toRows)
private def box30612_8_gram55_run0 : Option (Grid 12) := box30612_8_gram55_run0Rows.map Grid.ofRows
private theorem box30612_8_gram55_run0_eq : (box30612_8_gram51_right.bind (run row30612Orientation.signs 32 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a1639163816380637153b04253718061316086b963b931b886a74297a287b17581a471a47694a184b093b683a16381637153316053ba63b982b994a8b498b398a398)) = box30612_8_gram55_run0 := by decide +kernel

private def box30612_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram55_run0.bind (run row30612Orientation.signs 16 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a163))).map Grid.toRows)
private def box30612_8_gram55_run32 : Option (Grid 12) := box30612_8_gram55_run32Rows.map Grid.ofRows
private theorem box30612_8_gram55_run32_eq : (box30612_8_gram55_run0.bind (run row30612Orientation.signs 16 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a163)) = box30612_8_gram55_run32 := by decide +kernel

private theorem box30612_8_gram55_run : box30612_8_gram51_right.bind (run row30612Orientation.signs 48 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a1639163816380637153b04253718061316086b963b931b886a74297a287b17581a471a47694a184b093b683a16381637153316053ba63b982b994a8b498b398a398) = box30612_8_gram55_run32 :=
  run_from_eq row30612Orientation.signs 32 16 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a1639163816380637153b04253718061316086b963b931b886a74297a287b17581a471a47694a184b093b683a16381637153316053ba63b982b994a8b498b398a398 box30612_8_gram55_run0_eq (box30612_8_gram55_run32_eq)

def box30612_8_gram55 : Tree 12 := .close 48 0x642142b06130213032b931b84297219792a6b17581a471a4a184b1a3b083a1639163816380637153b04253718061316086b963b931b886a74297a287b17581a471a47694a184b093b683a16381637153316053ba63b982b994a8b498b398a398
private theorem box30612_8_gram55_checked : box30612_8_gram55.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram55_run (by decide +kernel)

def box30612_8_gram51 : Tree 12 := .split 6 0x71a4b683b7a874a873a886a7 8 9 (103456097360774) box30612_8_gram52 box30612_8_gram55
private theorem box30612_8_gram51_checked : box30612_8_gram51.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram51_run box30612_8_gram51_left_eq box30612_8_gram51_right_eq box30612_8_gram52_checked box30612_8_gram55_checked

def box30612_8_gram47 : Tree 12 := .split 4 0x76a2a28782b9b398 8 10 (-104660670382451) box30612_8_gram48 box30612_8_gram51
theorem box30612_8_gram47_checked : box30612_8_gram47.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram47_run box30612_8_gram47_left_eq box30612_8_gram47_right_eq box30612_8_gram48_checked box30612_8_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
