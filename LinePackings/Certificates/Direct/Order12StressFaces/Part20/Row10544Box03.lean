module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10544_3_start : Option (Grid 12) := box10544_3_startRows.map Grid.ofRows
private theorem box10544_3_start_eq : (some (angleStart row10544Pattern row10544Cuts (204896190859312, 205265626766245))) = box10544_3_start := by decide +kernel

private def box10544_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_start.bind (run row10544Orientation.signs 18 0x4031213032109231213043103210b26565b290312130321082b6b2654391904140312130))).map Grid.toRows)
private def box10544_3_gram0_run0 : Option (Grid 12) := box10544_3_gram0_run0Rows.map Grid.ofRows
private theorem box10544_3_gram0_run0_eq : (box10544_3_start.bind (run row10544Orientation.signs 18 0x4031213032109231213043103210b26565b290312130321082b6b2654391904140312130)) = box10544_3_gram0_run0 := by decide +kernel

private theorem box10544_3_gram0_run : box10544_3_start.bind (run row10544Orientation.signs 18 0x4031213032109231213043103210b26565b290312130321082b6b2654391904140312130) = box10544_3_gram0_run0 :=
  box10544_3_gram0_run0_eq

private def box10544_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram0_run0 0 0 7 8 (113378073571005) false).map Grid.toRows)
private def box10544_3_gram0_left : Option (Grid 12) := box10544_3_gram0_leftRows.map Grid.ofRows
private theorem box10544_3_gram0_left_eq : splitChild? row10544Orientation.signs box10544_3_gram0_run0 0 0 7 8 (113378073571005) false = box10544_3_gram0_left := by decide +kernel

private def box10544_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram0_run0 0 0 7 8 (113378073571005) true).map Grid.toRows)
private def box10544_3_gram0_right : Option (Grid 12) := box10544_3_gram0_rightRows.map Grid.ofRows
private theorem box10544_3_gram0_right_eq : splitChild? row10544Orientation.signs box10544_3_gram0_run0 0 0 7 8 (113378073571005) true = box10544_3_gram0_right := by decide +kernel

private def box10544_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram0_left.bind (run row10544Orientation.signs 17 0x8143b04343104031431064984031431086b9b073b94340314310b387708340314310))).map Grid.toRows)
private def box10544_3_gram1_run0 : Option (Grid 12) := box10544_3_gram1_run0Rows.map Grid.ofRows
private theorem box10544_3_gram1_run0_eq : (box10544_3_gram0_left.bind (run row10544Orientation.signs 17 0x8143b04343104031431064984031431086b9b073b94340314310b387708340314310)) = box10544_3_gram1_run0 := by decide +kernel

private theorem box10544_3_gram1_run : box10544_3_gram0_left.bind (run row10544Orientation.signs 17 0x8143b04343104031431064984031431086b9b073b94340314310b387708340314310) = box10544_3_gram1_run0 :=
  box10544_3_gram1_run0_eq

private def box10544_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram1_run0 0 0 4 7 (-101114661619316) false).map Grid.toRows)
private def box10544_3_gram1_left : Option (Grid 12) := box10544_3_gram1_leftRows.map Grid.ofRows
private theorem box10544_3_gram1_left_eq : splitChild? row10544Orientation.signs box10544_3_gram1_run0 0 0 4 7 (-101114661619316) false = box10544_3_gram1_left := by decide +kernel

private def box10544_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram1_run0 0 0 4 7 (-101114661619316) true).map Grid.toRows)
private def box10544_3_gram1_right : Option (Grid 12) := box10544_3_gram1_rightRows.map Grid.ofRows
private theorem box10544_3_gram1_right_eq : splitChild? row10544Orientation.signs box10544_3_gram1_run0 0 0 4 7 (-101114661619316) true = box10544_3_gram1_right := by decide +kernel

private theorem box10544_3_gram2_run : box10544_3_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_3_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_3_gram1_left

private def box10544_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram1_left 0 0 7 8 (67434296973385) false).map Grid.toRows)
private def box10544_3_gram2_left : Option (Grid 12) := box10544_3_gram2_leftRows.map Grid.ofRows
private theorem box10544_3_gram2_left_eq : splitChild? row10544Orientation.signs box10544_3_gram1_left 0 0 7 8 (67434296973385) false = box10544_3_gram2_left := by decide +kernel

private def box10544_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram1_left 0 0 7 8 (67434296973385) true).map Grid.toRows)
private def box10544_3_gram2_right : Option (Grid 12) := box10544_3_gram2_rightRows.map Grid.ofRows
private theorem box10544_3_gram2_right_eq : splitChild? row10544Orientation.signs box10544_3_gram1_left 0 0 7 8 (67434296973385) true = box10544_3_gram2_right := by decide +kernel

private def box10544_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram2_left.bind (run row10544Orientation.signs 20 0x40314380431040988094906292b140b1b480b98660b48694b183b073b94364b0b387b08770838173))).map Grid.toRows)
private def box10544_3_gram3_run0 : Option (Grid 12) := box10544_3_gram3_run0Rows.map Grid.ofRows
private theorem box10544_3_gram3_run0_eq : (box10544_3_gram2_left.bind (run row10544Orientation.signs 20 0x40314380431040988094906292b140b1b480b98660b48694b183b073b94364b0b387b08770838173)) = box10544_3_gram3_run0 := by decide +kernel

private theorem box10544_3_gram3_run : box10544_3_gram2_left.bind (run row10544Orientation.signs 20 0x40314380431040988094906292b140b1b480b98660b48694b183b073b94364b0b387b08770838173) = box10544_3_gram3_run0 :=
  box10544_3_gram3_run0_eq

def box10544_3_gram3 : Tree 12 := .close 20 0x40314380431040988094906292b140b1b480b98660b48694b183b073b94364b0b387b08770838173
private theorem box10544_3_gram3_checked : box10544_3_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram3_run (by decide +kernel)

private def box10544_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram2_right.bind (run row10544Orientation.signs 2 0xb1836487))).map Grid.toRows)
private def box10544_3_gram4_run0 : Option (Grid 12) := box10544_3_gram4_run0Rows.map Grid.ofRows
private theorem box10544_3_gram4_run0_eq : (box10544_3_gram2_right.bind (run row10544Orientation.signs 2 0xb1836487)) = box10544_3_gram4_run0 := by decide +kernel

private theorem box10544_3_gram4_run : box10544_3_gram2_right.bind (run row10544Orientation.signs 2 0xb1836487) = box10544_3_gram4_run0 :=
  box10544_3_gram4_run0_eq

private def box10544_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram4_run0 0 0 4 7 (-138260578094524) false).map Grid.toRows)
private def box10544_3_gram4_left : Option (Grid 12) := box10544_3_gram4_leftRows.map Grid.ofRows
private theorem box10544_3_gram4_left_eq : splitChild? row10544Orientation.signs box10544_3_gram4_run0 0 0 4 7 (-138260578094524) false = box10544_3_gram4_left := by decide +kernel

private def box10544_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram4_run0 0 0 4 7 (-138260578094524) true).map Grid.toRows)
private def box10544_3_gram4_right : Option (Grid 12) := box10544_3_gram4_rightRows.map Grid.ofRows
private theorem box10544_3_gram4_right_eq : splitChild? row10544Orientation.signs box10544_3_gram4_run0 0 0 4 7 (-138260578094524) true = box10544_3_gram4_right := by decide +kernel

private def box10544_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_3_gram5_run0 : Option (Grid 12) := box10544_3_gram5_run0Rows.map Grid.ofRows
private theorem box10544_3_gram5_run0_eq : (box10544_3_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_3_gram5_run0 := by decide +kernel

private theorem box10544_3_gram5_run : box10544_3_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_3_gram5_run0 :=
  box10544_3_gram5_run0_eq

def box10544_3_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_3_gram5_checked : box10544_3_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram5_run (by decide +kernel)

private def box10544_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram4_right.bind (run row10544Orientation.signs 21 0x6498869440316498869464988694649886946498869464988694649886944391649886949184b1748174))).map Grid.toRows)
private def box10544_3_gram6_run0 : Option (Grid 12) := box10544_3_gram6_run0Rows.map Grid.ofRows
private theorem box10544_3_gram6_run0_eq : (box10544_3_gram4_right.bind (run row10544Orientation.signs 21 0x6498869440316498869464988694649886946498869464988694649886944391649886949184b1748174)) = box10544_3_gram6_run0 := by decide +kernel

private theorem box10544_3_gram6_run : box10544_3_gram4_right.bind (run row10544Orientation.signs 21 0x6498869440316498869464988694649886946498869464988694649886944391649886949184b1748174) = box10544_3_gram6_run0 :=
  box10544_3_gram6_run0_eq

private def box10544_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram6_run0 0 0 7 8 (90406185272195) false).map Grid.toRows)
private def box10544_3_gram6_left : Option (Grid 12) := box10544_3_gram6_leftRows.map Grid.ofRows
private theorem box10544_3_gram6_left_eq : splitChild? row10544Orientation.signs box10544_3_gram6_run0 0 0 7 8 (90406185272195) false = box10544_3_gram6_left := by decide +kernel

private def box10544_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram6_run0 0 0 7 8 (90406185272195) true).map Grid.toRows)
private def box10544_3_gram6_right : Option (Grid 12) := box10544_3_gram6_rightRows.map Grid.ofRows
private theorem box10544_3_gram6_right_eq : splitChild? row10544Orientation.signs box10544_3_gram6_run0 0 0 7 8 (90406185272195) true = box10544_3_gram6_right := by decide +kernel

private def box10544_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram6_left.bind (run row10544Orientation.signs 32 0x9062923190313240913043989310906292b19031913093104296b9868694906292b1649842b6b98660b4869464b064988694b183b073b9436487b387708340314310))).map Grid.toRows)
private def box10544_3_gram7_run0 : Option (Grid 12) := box10544_3_gram7_run0Rows.map Grid.ofRows
private theorem box10544_3_gram7_run0_eq : (box10544_3_gram6_left.bind (run row10544Orientation.signs 32 0x9062923190313240913043989310906292b19031913093104296b9868694906292b1649842b6b98660b4869464b064988694b183b073b9436487b387708340314310)) = box10544_3_gram7_run0 := by decide +kernel

private def box10544_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram7_run0.bind (run row10544Orientation.signs 1 0x9062))).map Grid.toRows)
private def box10544_3_gram7_run32 : Option (Grid 12) := box10544_3_gram7_run32Rows.map Grid.ofRows
private theorem box10544_3_gram7_run32_eq : (box10544_3_gram7_run0.bind (run row10544Orientation.signs 1 0x9062)) = box10544_3_gram7_run32 := by decide +kernel

private theorem box10544_3_gram7_run : box10544_3_gram6_left.bind (run row10544Orientation.signs 33 0x9062923190313240913043989310906292b19031913093104296b9868694906292b1649842b6b98660b4869464b064988694b183b073b9436487b387708340314310) = box10544_3_gram7_run32 :=
  run_from_eq row10544Orientation.signs 32 1 0x9062923190313240913043989310906292b19031913093104296b9868694906292b1649842b6b98660b4869464b064988694b183b073b9436487b387708340314310 box10544_3_gram7_run0_eq (box10544_3_gram7_run32_eq)

def box10544_3_gram7 : Tree 12 := .close 33 0x9062923190313240913043989310906292b19031913093104296b9868694906292b1649842b6b98660b4869464b064988694b183b073b9436487b387708340314310
private theorem box10544_3_gram7_checked : box10544_3_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram7_run (by decide +kernel)

private def box10544_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram6_right.bind (run row10544Orientation.signs 32 0x9271726197212170726061309710708663b461a486946084a674a174a18371837083906292b1803140316498648763874387b187b986978470846084867481747183))).map Grid.toRows)
private def box10544_3_gram8_run0 : Option (Grid 12) := box10544_3_gram8_run0Rows.map Grid.ofRows
private theorem box10544_3_gram8_run0_eq : (box10544_3_gram6_right.bind (run row10544Orientation.signs 32 0x9271726197212170726061309710708663b461a486946084a674a174a18371837083906292b1803140316498648763874387b187b986978470846084867481747183)) = box10544_3_gram8_run0 := by decide +kernel

private def box10544_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram8_run0.bind (run row10544Orientation.signs 1 0x9271))).map Grid.toRows)
private def box10544_3_gram8_run32 : Option (Grid 12) := box10544_3_gram8_run32Rows.map Grid.ofRows
private theorem box10544_3_gram8_run32_eq : (box10544_3_gram8_run0.bind (run row10544Orientation.signs 1 0x9271)) = box10544_3_gram8_run32 := by decide +kernel

private theorem box10544_3_gram8_run : box10544_3_gram6_right.bind (run row10544Orientation.signs 33 0x9271726197212170726061309710708663b461a486946084a674a174a18371837083906292b1803140316498648763874387b187b986978470846084867481747183) = box10544_3_gram8_run32 :=
  run_from_eq row10544Orientation.signs 32 1 0x9271726197212170726061309710708663b461a486946084a674a174a18371837083906292b1803140316498648763874387b187b986978470846084867481747183 box10544_3_gram8_run0_eq (box10544_3_gram8_run32_eq)

def box10544_3_gram8 : Tree 12 := .close 33 0x9271726197212170726061309710708663b461a486946084a674a174a18371837083906292b1803140316498648763874387b187b986978470846084867481747183
private theorem box10544_3_gram8_checked : box10544_3_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_3_gram8_run (by decide +kernel)

def box10544_3_gram6 : Tree 12 := .split 21 0x6498869440316498869464988694649886946498869464988694649886944391649886949184b1748174 7 8 (90406185272195) box10544_3_gram7 box10544_3_gram8
private theorem box10544_3_gram6_checked : box10544_3_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram6_run box10544_3_gram6_left_eq box10544_3_gram6_right_eq box10544_3_gram7_checked box10544_3_gram8_checked

def box10544_3_gram4 : Tree 12 := .split 2 0xb1836487 4 7 (-138260578094524) box10544_3_gram5 box10544_3_gram6
private theorem box10544_3_gram4_checked : box10544_3_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram4_run box10544_3_gram4_left_eq box10544_3_gram4_right_eq box10544_3_gram5_checked box10544_3_gram6_checked

def box10544_3_gram2 : Tree 12 := .split 0 0x0 7 8 (67434296973385) box10544_3_gram3 box10544_3_gram4
private theorem box10544_3_gram2_checked : box10544_3_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_3_gram2_run box10544_3_gram2_left_eq box10544_3_gram2_right_eq box10544_3_gram3_checked box10544_3_gram4_checked

private theorem box10544_3_gram9_run : box10544_3_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_3_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_3_gram1_right

private def box10544_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram1_right 0 0 7 8 (67434296973385) false).map Grid.toRows)
private def box10544_3_gram9_left : Option (Grid 12) := box10544_3_gram9_leftRows.map Grid.ofRows
private theorem box10544_3_gram9_left_eq : splitChild? row10544Orientation.signs box10544_3_gram1_right 0 0 7 8 (67434296973385) false = box10544_3_gram9_left := by decide +kernel

private def box10544_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram1_right 0 0 7 8 (67434296973385) true).map Grid.toRows)
private def box10544_3_gram9_right : Option (Grid 12) := box10544_3_gram9_rightRows.map Grid.ofRows
private theorem box10544_3_gram9_right_eq : splitChild? row10544Orientation.signs box10544_3_gram1_right 0 0 7 8 (67434296973385) true = box10544_3_gram9_right := by decide +kernel

private def box10544_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram9_left.bind (run row10544Orientation.signs 19 0x719661b4978497b174b161b0b4806120649860b48694b183b073b94364b0b387b08770838173))).map Grid.toRows)
private def box10544_3_gram10_run0 : Option (Grid 12) := box10544_3_gram10_run0Rows.map Grid.ofRows
private theorem box10544_3_gram10_run0_eq : (box10544_3_gram9_left.bind (run row10544Orientation.signs 19 0x719661b4978497b174b161b0b4806120649860b48694b183b073b94364b0b387b08770838173)) = box10544_3_gram10_run0 := by decide +kernel

private theorem box10544_3_gram10_run : box10544_3_gram9_left.bind (run row10544Orientation.signs 19 0x719661b4978497b174b161b0b4806120649860b48694b183b073b94364b0b387b08770838173) = box10544_3_gram10_run0 :=
  box10544_3_gram10_run0_eq

def box10544_3_gram10 : Tree 12 := .close 19 0x719661b4978497b174b161b0b4806120649860b48694b183b073b94364b0b387b08770838173
private theorem box10544_3_gram10_checked : box10544_3_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram10_run (by decide +kernel)

private def box10544_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram9_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_3_gram11_run0 : Option (Grid 12) := box10544_3_gram11_run0Rows.map Grid.ofRows
private theorem box10544_3_gram11_run0_eq : (box10544_3_gram9_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_3_gram11_run0 := by decide +kernel

private theorem box10544_3_gram11_run : box10544_3_gram9_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_3_gram11_run0 :=
  box10544_3_gram11_run0_eq

private def box10544_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram11_run0 0 0 4 7 (-58971463387979) false).map Grid.toRows)
private def box10544_3_gram11_left : Option (Grid 12) := box10544_3_gram11_leftRows.map Grid.ofRows
private theorem box10544_3_gram11_left_eq : splitChild? row10544Orientation.signs box10544_3_gram11_run0 0 0 4 7 (-58971463387979) false = box10544_3_gram11_left := by decide +kernel

private def box10544_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram11_run0 0 0 4 7 (-58971463387979) true).map Grid.toRows)
private def box10544_3_gram11_right : Option (Grid 12) := box10544_3_gram11_rightRows.map Grid.ofRows
private theorem box10544_3_gram11_right_eq : splitChild? row10544Orientation.signs box10544_3_gram11_run0 0 0 4 7 (-58971463387979) true = box10544_3_gram11_right := by decide +kernel

private theorem box10544_3_gram12_run : box10544_3_gram11_left.bind (run row10544Orientation.signs 0 0x0) = box10544_3_gram11_left :=
  run_from_zero row10544Orientation.signs 0 box10544_3_gram11_left

private def box10544_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram11_left 0 0 7 8 (90406185272195) false).map Grid.toRows)
private def box10544_3_gram12_left : Option (Grid 12) := box10544_3_gram12_leftRows.map Grid.ofRows
private theorem box10544_3_gram12_left_eq : splitChild? row10544Orientation.signs box10544_3_gram11_left 0 0 7 8 (90406185272195) false = box10544_3_gram12_left := by decide +kernel

private def box10544_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram11_left 0 0 7 8 (90406185272195) true).map Grid.toRows)
private def box10544_3_gram12_right : Option (Grid 12) := box10544_3_gram12_rightRows.map Grid.ofRows
private theorem box10544_3_gram12_right_eq : splitChild? row10544Orientation.signs box10544_3_gram11_left 0 0 7 8 (90406185272195) true = box10544_3_gram12_right := by decide +kernel

private def box10544_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram12_left.bind (run row10544Orientation.signs 32 0x431040988094906292719761729661b49271649872968694927161b0613063b86498729660b48694927164987296869492b16498b98686946498869464b0b183b073b3876387978470838173))).map Grid.toRows)
private def box10544_3_gram13_run0 : Option (Grid 12) := box10544_3_gram13_run0Rows.map Grid.ofRows
private theorem box10544_3_gram13_run0_eq : (box10544_3_gram12_left.bind (run row10544Orientation.signs 32 0x431040988094906292719761729661b49271649872968694927161b0613063b86498729660b48694927164987296869492b16498b98686946498869464b0b183b073b3876387978470838173)) = box10544_3_gram13_run0 := by decide +kernel

private def box10544_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram13_run0.bind (run row10544Orientation.signs 6 0x431040988094906292719761))).map Grid.toRows)
private def box10544_3_gram13_run32 : Option (Grid 12) := box10544_3_gram13_run32Rows.map Grid.ofRows
private theorem box10544_3_gram13_run32_eq : (box10544_3_gram13_run0.bind (run row10544Orientation.signs 6 0x431040988094906292719761)) = box10544_3_gram13_run32 := by decide +kernel

private theorem box10544_3_gram13_run : box10544_3_gram12_left.bind (run row10544Orientation.signs 38 0x431040988094906292719761729661b49271649872968694927161b0613063b86498729660b48694927164987296869492b16498b98686946498869464b0b183b073b3876387978470838173) = box10544_3_gram13_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x431040988094906292719761729661b49271649872968694927161b0613063b86498729660b48694927164987296869492b16498b98686946498869464b0b183b073b3876387978470838173 box10544_3_gram13_run0_eq (box10544_3_gram13_run32_eq)

def box10544_3_gram13 : Tree 12 := .close 38 0x431040988094906292719761729661b49271649872968694927161b0613063b86498729660b48694927164987296869492b16498b98686946498869464b0b183b073b3876387978470838173
private theorem box10544_3_gram13_checked : box10544_3_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram13_run (by decide +kernel)

private def box10544_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram12_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387))).map Grid.toRows)
private def box10544_3_gram14_run0 : Option (Grid 12) := box10544_3_gram14_run0Rows.map Grid.ofRows
private theorem box10544_3_gram14_run0_eq : (box10544_3_gram12_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387)) = box10544_3_gram14_run0 := by decide +kernel

private theorem box10544_3_gram14_run : box10544_3_gram12_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387) = box10544_3_gram14_run0 :=
  box10544_3_gram14_run0_eq

private def box10544_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram14_run0 0 0 4 7 (-80043062503648) false).map Grid.toRows)
private def box10544_3_gram14_left : Option (Grid 12) := box10544_3_gram14_leftRows.map Grid.ofRows
private theorem box10544_3_gram14_left_eq : splitChild? row10544Orientation.signs box10544_3_gram14_run0 0 0 4 7 (-80043062503648) false = box10544_3_gram14_left := by decide +kernel

private def box10544_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram14_run0 0 0 4 7 (-80043062503648) true).map Grid.toRows)
private def box10544_3_gram14_right : Option (Grid 12) := box10544_3_gram14_rightRows.map Grid.ofRows
private theorem box10544_3_gram14_right_eq : splitChild? row10544Orientation.signs box10544_3_gram14_run0 0 0 4 7 (-80043062503648) true = box10544_3_gram14_right := by decide +kernel

private def box10544_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram14_left.bind (run row10544Orientation.signs 20 0x906292319031324091309310431040984296906292b1b98686946084649842b68694b1836487b174))).map Grid.toRows)
private def box10544_3_gram15_run0 : Option (Grid 12) := box10544_3_gram15_run0Rows.map Grid.ofRows
private theorem box10544_3_gram15_run0_eq : (box10544_3_gram14_left.bind (run row10544Orientation.signs 20 0x906292319031324091309310431040984296906292b1b98686946084649842b68694b1836487b174)) = box10544_3_gram15_run0 := by decide +kernel

private theorem box10544_3_gram15_run : box10544_3_gram14_left.bind (run row10544Orientation.signs 20 0x906292319031324091309310431040984296906292b1b98686946084649842b68694b1836487b174) = box10544_3_gram15_run0 :=
  box10544_3_gram15_run0_eq

def box10544_3_gram15 : Tree 12 := .close 20 0x906292319031324091309310431040984296906292b1b98686946084649842b68694b1836487b174
private theorem box10544_3_gram15_checked : box10544_3_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram15_run (by decide +kernel)

private def box10544_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram14_right.bind (run row10544Orientation.signs 23 0x43104098809490629271729660b491848174718381439271403143107296918481439271403143b7978491848174))).map Grid.toRows)
private def box10544_3_gram16_run0 : Option (Grid 12) := box10544_3_gram16_run0Rows.map Grid.ofRows
private theorem box10544_3_gram16_run0_eq : (box10544_3_gram14_right.bind (run row10544Orientation.signs 23 0x43104098809490629271729660b491848174718381439271403143107296918481439271403143b7978491848174)) = box10544_3_gram16_run0 := by decide +kernel

private theorem box10544_3_gram16_run : box10544_3_gram14_right.bind (run row10544Orientation.signs 23 0x43104098809490629271729660b491848174718381439271403143107296918481439271403143b7978491848174) = box10544_3_gram16_run0 :=
  box10544_3_gram16_run0_eq

def box10544_3_gram16 : Tree 12 := .close 23 0x43104098809490629271729660b491848174718381439271403143107296918481439271403143b7978491848174
private theorem box10544_3_gram16_checked : box10544_3_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_3_gram16_run (by decide +kernel)

def box10544_3_gram14 : Tree 12 := .split 5 0x649886b9b073b943b387 4 7 (-80043062503648) box10544_3_gram15 box10544_3_gram16
private theorem box10544_3_gram14_checked : box10544_3_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram14_run box10544_3_gram14_left_eq box10544_3_gram14_right_eq box10544_3_gram15_checked box10544_3_gram16_checked

def box10544_3_gram12 : Tree 12 := .split 0 0x0 7 8 (90406185272195) box10544_3_gram13 box10544_3_gram14
private theorem box10544_3_gram12_checked : box10544_3_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_3_gram12_run box10544_3_gram12_left_eq box10544_3_gram12_right_eq box10544_3_gram13_checked box10544_3_gram14_checked

private def box10544_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram11_right.bind (run row10544Orientation.signs 10 0x43104098907660b4978470848041403143b78174))).map Grid.toRows)
private def box10544_3_gram17_run0 : Option (Grid 12) := box10544_3_gram17_run0Rows.map Grid.ofRows
private theorem box10544_3_gram17_run0_eq : (box10544_3_gram11_right.bind (run row10544Orientation.signs 10 0x43104098907660b4978470848041403143b78174)) = box10544_3_gram17_run0 := by decide +kernel

private theorem box10544_3_gram17_run : box10544_3_gram11_right.bind (run row10544Orientation.signs 10 0x43104098907660b4978470848041403143b78174) = box10544_3_gram17_run0 :=
  box10544_3_gram17_run0_eq

def box10544_3_gram17 : Tree 12 := .close 10 0x43104098907660b4978470848041403143b78174
private theorem box10544_3_gram17_checked : box10544_3_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_3_gram17_run (by decide +kernel)

def box10544_3_gram11 : Tree 12 := .split 1 0xb387 4 7 (-58971463387979) box10544_3_gram12 box10544_3_gram17
private theorem box10544_3_gram11_checked : box10544_3_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram11_run box10544_3_gram11_left_eq box10544_3_gram11_right_eq box10544_3_gram12_checked box10544_3_gram17_checked

def box10544_3_gram9 : Tree 12 := .split 0 0x0 7 8 (67434296973385) box10544_3_gram10 box10544_3_gram11
private theorem box10544_3_gram9_checked : box10544_3_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram9_run box10544_3_gram9_left_eq box10544_3_gram9_right_eq box10544_3_gram10_checked box10544_3_gram11_checked

def box10544_3_gram1 : Tree 12 := .split 17 0x8143b04343104031431064984031431086b9b073b94340314310b387708340314310 4 7 (-101114661619316) box10544_3_gram2 box10544_3_gram9
private theorem box10544_3_gram1_checked : box10544_3_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_3_gram1_run box10544_3_gram1_left_eq box10544_3_gram1_right_eq box10544_3_gram2_checked box10544_3_gram9_checked

private def box10544_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram0_right.bind (run row10544Orientation.signs 15 0xa04143106498a183814340314310403143104031431086b975a840314310))).map Grid.toRows)
private def box10544_3_gram18_run0 : Option (Grid 12) := box10544_3_gram18_run0Rows.map Grid.ofRows
private theorem box10544_3_gram18_run0_eq : (box10544_3_gram0_right.bind (run row10544Orientation.signs 15 0xa04143106498a183814340314310403143104031431086b975a840314310)) = box10544_3_gram18_run0 := by decide +kernel

private theorem box10544_3_gram18_run : box10544_3_gram0_right.bind (run row10544Orientation.signs 15 0xa04143106498a183814340314310403143104031431086b975a840314310) = box10544_3_gram18_run0 :=
  box10544_3_gram18_run0_eq

private def box10544_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram18_run0 0 0 4 7 (-76510369327623) false).map Grid.toRows)
private def box10544_3_gram18_left : Option (Grid 12) := box10544_3_gram18_leftRows.map Grid.ofRows
private theorem box10544_3_gram18_left_eq : splitChild? row10544Orientation.signs box10544_3_gram18_run0 0 0 4 7 (-76510369327623) false = box10544_3_gram18_left := by decide +kernel

private def box10544_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram18_run0 0 0 4 7 (-76510369327623) true).map Grid.toRows)
private def box10544_3_gram18_right : Option (Grid 12) := box10544_3_gram18_rightRows.map Grid.ofRows
private theorem box10544_3_gram18_right_eq : splitChild? row10544Orientation.signs box10544_3_gram18_run0 0 0 4 7 (-76510369327623) true = box10544_3_gram18_right := by decide +kernel

private def box10544_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram18_left.bind (run row10544Orientation.signs 26 0x209660949062923190314031324043b96498b38742b64296b9868794869491846084927164986487978486748174718387417480))).map Grid.toRows)
private def box10544_3_gram19_run0 : Option (Grid 12) := box10544_3_gram19_run0Rows.map Grid.ofRows
private theorem box10544_3_gram19_run0_eq : (box10544_3_gram18_left.bind (run row10544Orientation.signs 26 0x209660949062923190314031324043b96498b38742b64296b9868794869491846084927164986487978486748174718387417480)) = box10544_3_gram19_run0 := by decide +kernel

private theorem box10544_3_gram19_run : box10544_3_gram18_left.bind (run row10544Orientation.signs 26 0x209660949062923190314031324043b96498b38742b64296b9868794869491846084927164986487978486748174718387417480) = box10544_3_gram19_run0 :=
  box10544_3_gram19_run0_eq

def box10544_3_gram19 : Tree 12 := .close 26 0x209660949062923190314031324043b96498b38742b64296b9868794869491846084927164986487978486748174718387417480
private theorem box10544_3_gram19_checked : box10544_3_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram19_run (by decide +kernel)

private def box10544_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram18_right.bind (run row10544Orientation.signs 1 0x8794))).map Grid.toRows)
private def box10544_3_gram20_run0 : Option (Grid 12) := box10544_3_gram20_run0Rows.map Grid.ofRows
private theorem box10544_3_gram20_run0_eq : (box10544_3_gram18_right.bind (run row10544Orientation.signs 1 0x8794)) = box10544_3_gram20_run0 := by decide +kernel

private theorem box10544_3_gram20_run : box10544_3_gram18_right.bind (run row10544Orientation.signs 1 0x8794) = box10544_3_gram20_run0 :=
  box10544_3_gram20_run0_eq

private def box10544_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram20_run0 0 0 7 8 (146757288662811) false).map Grid.toRows)
private def box10544_3_gram20_left : Option (Grid 12) := box10544_3_gram20_leftRows.map Grid.ofRows
private theorem box10544_3_gram20_left_eq : splitChild? row10544Orientation.signs box10544_3_gram20_run0 0 0 7 8 (146757288662811) false = box10544_3_gram20_left := by decide +kernel

private def box10544_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram20_run0 0 0 7 8 (146757288662811) true).map Grid.toRows)
private def box10544_3_gram20_right : Option (Grid 12) := box10544_3_gram20_rightRows.map Grid.ofRows
private theorem box10544_3_gram20_right_eq : splitChild? row10544Orientation.signs box10544_3_gram20_run0 0 0 7 8 (146757288662811) true = box10544_3_gram20_right := by decide +kernel

private def box10544_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram20_left.bind (run row10544Orientation.signs 3 0xb943b3877083))).map Grid.toRows)
private def box10544_3_gram21_run0 : Option (Grid 12) := box10544_3_gram21_run0Rows.map Grid.ofRows
private theorem box10544_3_gram21_run0_eq : (box10544_3_gram20_left.bind (run row10544Orientation.signs 3 0xb943b3877083)) = box10544_3_gram21_run0 := by decide +kernel

private theorem box10544_3_gram21_run : box10544_3_gram20_left.bind (run row10544Orientation.signs 3 0xb943b3877083) = box10544_3_gram21_run0 :=
  box10544_3_gram21_run0_eq

private def box10544_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram21_run0 0 0 4 7 (-46669317242133) false).map Grid.toRows)
private def box10544_3_gram21_left : Option (Grid 12) := box10544_3_gram21_leftRows.map Grid.ofRows
private theorem box10544_3_gram21_left_eq : splitChild? row10544Orientation.signs box10544_3_gram21_run0 0 0 4 7 (-46669317242133) false = box10544_3_gram21_left := by decide +kernel

private def box10544_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram21_run0 0 0 4 7 (-46669317242133) true).map Grid.toRows)
private def box10544_3_gram21_right : Option (Grid 12) := box10544_3_gram21_rightRows.map Grid.ofRows
private theorem box10544_3_gram21_right_eq : splitChild? row10544Orientation.signs box10544_3_gram21_run0 0 0 4 7 (-46669317242133) true = box10544_3_gram21_right := by decide +kernel

private def box10544_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram21_left.bind (run row10544Orientation.signs 25 0x6498869464988694649886946498869464988694906264988694608464988694927164988694718364986487978486748174))).map Grid.toRows)
private def box10544_3_gram22_run0 : Option (Grid 12) := box10544_3_gram22_run0Rows.map Grid.ofRows
private theorem box10544_3_gram22_run0_eq : (box10544_3_gram21_left.bind (run row10544Orientation.signs 25 0x6498869464988694649886946498869464988694906264988694608464988694927164988694718364986487978486748174)) = box10544_3_gram22_run0 := by decide +kernel

private theorem box10544_3_gram22_run : box10544_3_gram21_left.bind (run row10544Orientation.signs 25 0x6498869464988694649886946498869464988694906264988694608464988694927164988694718364986487978486748174) = box10544_3_gram22_run0 :=
  box10544_3_gram22_run0_eq

private def box10544_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram22_run0 0 0 7 8 (130067681116908) false).map Grid.toRows)
private def box10544_3_gram22_left : Option (Grid 12) := box10544_3_gram22_leftRows.map Grid.ofRows
private theorem box10544_3_gram22_left_eq : splitChild? row10544Orientation.signs box10544_3_gram22_run0 0 0 7 8 (130067681116908) false = box10544_3_gram22_left := by decide +kernel

private def box10544_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_3_gram22_run0 0 0 7 8 (130067681116908) true).map Grid.toRows)
private def box10544_3_gram22_right : Option (Grid 12) := box10544_3_gram22_rightRows.map Grid.ofRows
private theorem box10544_3_gram22_right_eq : splitChild? row10544Orientation.signs box10544_3_gram22_run0 0 0 7 8 (130067681116908) true = box10544_3_gram22_right := by decide +kernel

private def box10544_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram22_left.bind (run row10544Orientation.signs 32 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8b498649843b7b986869490847183b94381439062927140314310b498649843b760847183b943814340314310b498b9868694b9434031649843b7b38786947083))).map Grid.toRows)
private def box10544_3_gram23_run0 : Option (Grid 12) := box10544_3_gram23_run0Rows.map Grid.ofRows
private theorem box10544_3_gram23_run0_eq : (box10544_3_gram22_left.bind (run row10544Orientation.signs 32 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8b498649843b7b986869490847183b94381439062927140314310b498649843b760847183b943814340314310b498b9868694b9434031649843b7b38786947083)) = box10544_3_gram23_run0 := by decide +kernel

private def box10544_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram23_run0.bind (run row10544Orientation.signs 30 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8))).map Grid.toRows)
private def box10544_3_gram23_run32 : Option (Grid 12) := box10544_3_gram23_run32Rows.map Grid.ofRows
private theorem box10544_3_gram23_run32_eq : (box10544_3_gram23_run0.bind (run row10544Orientation.signs 30 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8)) = box10544_3_gram23_run32 := by decide +kernel

private theorem box10544_3_gram23_run : box10544_3_gram22_left.bind (run row10544Orientation.signs 62 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8b498649843b7b986869490847183b94381439062927140314310b498649843b760847183b943814340314310b498b9868694b9434031649843b7b38786947083) = box10544_3_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 30 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8b498649843b7b986869490847183b94381439062927140314310b498649843b760847183b943814340314310b498b9868694b9434031649843b7b38786947083 box10544_3_gram23_run0_eq (box10544_3_gram23_run32_eq)

def box10544_3_gram23 : Tree 12 := .close 62 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7b9868694908471838073b943814390627091927140319130431093b8b498649843b7b986869490847183b94381439062927140314310b498649843b760847183b943814340314310b498b9868694b9434031649843b7b38786947083
private theorem box10544_3_gram23_checked : box10544_3_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_3_gram23_run (by decide +kernel)

private def box10544_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram22_right.bind (run row10544Orientation.signs 16 0x90848073906270919271403143b872a8b498b387b98697846084867491747183))).map Grid.toRows)
private def box10544_3_gram24_run0 : Option (Grid 12) := box10544_3_gram24_run0Rows.map Grid.ofRows
private theorem box10544_3_gram24_run0_eq : (box10544_3_gram22_right.bind (run row10544Orientation.signs 16 0x90848073906270919271403143b872a8b498b387b98697846084867491747183)) = box10544_3_gram24_run0 := by decide +kernel

private theorem box10544_3_gram24_run : box10544_3_gram22_right.bind (run row10544Orientation.signs 16 0x90848073906270919271403143b872a8b498b387b98697846084867491747183) = box10544_3_gram24_run0 :=
  box10544_3_gram24_run0_eq

def box10544_3_gram24 : Tree 12 := .close 16 0x90848073906270919271403143b872a8b498b387b98697846084867491747183
private theorem box10544_3_gram24_checked : box10544_3_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_3_gram24_run (by decide +kernel)

def box10544_3_gram22 : Tree 12 := .split 25 0x6498869464988694649886946498869464988694906264988694608464988694927164988694718364986487978486748174 7 8 (130067681116908) box10544_3_gram23 box10544_3_gram24
private theorem box10544_3_gram22_checked : box10544_3_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box10544_3_gram22_run box10544_3_gram22_left_eq box10544_3_gram22_right_eq box10544_3_gram23_checked box10544_3_gram24_checked

private def box10544_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram21_right.bind (run row10544Orientation.signs 18 0x90629231217032407230213090846074704340313240431042106498403186b943b742a7))).map Grid.toRows)
private def box10544_3_gram25_run0 : Option (Grid 12) := box10544_3_gram25_run0Rows.map Grid.ofRows
private theorem box10544_3_gram25_run0_eq : (box10544_3_gram21_right.bind (run row10544Orientation.signs 18 0x90629231217032407230213090846074704340313240431042106498403186b943b742a7)) = box10544_3_gram25_run0 := by decide +kernel

private theorem box10544_3_gram25_run : box10544_3_gram21_right.bind (run row10544Orientation.signs 18 0x90629231217032407230213090846074704340313240431042106498403186b943b742a7) = box10544_3_gram25_run0 :=
  box10544_3_gram25_run0_eq

def box10544_3_gram25 : Tree 12 := .close 18 0x90629231217032407230213090846074704340313240431042106498403186b943b742a7
private theorem box10544_3_gram25_checked : box10544_3_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box10544_3_gram25_run (by decide +kernel)

def box10544_3_gram21 : Tree 12 := .split 3 0xb943b3877083 4 7 (-46669317242133) box10544_3_gram22 box10544_3_gram25
private theorem box10544_3_gram21_checked : box10544_3_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box10544_3_gram21_run box10544_3_gram21_left_eq box10544_3_gram21_right_eq box10544_3_gram22_checked box10544_3_gram25_checked

private def box10544_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram20_right.bind (run row10544Orientation.signs 32 0x72617241423142a0324061302130432032ba43b8b49842b672a6a2964296b986a086ba65b2658694618460846193b9439271403143b872a8649863b786a765a7ba87a987a6876487b38797847183))).map Grid.toRows)
private def box10544_3_gram26_run0 : Option (Grid 12) := box10544_3_gram26_run0Rows.map Grid.ofRows
private theorem box10544_3_gram26_run0_eq : (box10544_3_gram20_right.bind (run row10544Orientation.signs 32 0x72617241423142a0324061302130432032ba43b8b49842b672a6a2964296b986a086ba65b2658694618460846193b9439271403143b872a8649863b786a765a7ba87a987a6876487b38797847183)) = box10544_3_gram26_run0 := by decide +kernel

private def box10544_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_3_gram26_run0.bind (run row10544Orientation.signs 7 0x72617241423142a0324061302130))).map Grid.toRows)
private def box10544_3_gram26_run32 : Option (Grid 12) := box10544_3_gram26_run32Rows.map Grid.ofRows
private theorem box10544_3_gram26_run32_eq : (box10544_3_gram26_run0.bind (run row10544Orientation.signs 7 0x72617241423142a0324061302130)) = box10544_3_gram26_run32 := by decide +kernel

private theorem box10544_3_gram26_run : box10544_3_gram20_right.bind (run row10544Orientation.signs 39 0x72617241423142a0324061302130432032ba43b8b49842b672a6a2964296b986a086ba65b2658694618460846193b9439271403143b872a8649863b786a765a7ba87a987a6876487b38797847183) = box10544_3_gram26_run32 :=
  run_from_eq row10544Orientation.signs 32 7 0x72617241423142a0324061302130432032ba43b8b49842b672a6a2964296b986a086ba65b2658694618460846193b9439271403143b872a8649863b786a765a7ba87a987a6876487b38797847183 box10544_3_gram26_run0_eq (box10544_3_gram26_run32_eq)

def box10544_3_gram26 : Tree 12 := .close 39 0x72617241423142a0324061302130432032ba43b8b49842b672a6a2964296b986a086ba65b2658694618460846193b9439271403143b872a8649863b786a765a7ba87a987a6876487b38797847183
private theorem box10544_3_gram26_checked : box10544_3_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_3_gram26_run (by decide +kernel)

def box10544_3_gram20 : Tree 12 := .split 1 0x8794 7 8 (146757288662811) box10544_3_gram21 box10544_3_gram26
private theorem box10544_3_gram20_checked : box10544_3_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram20_run box10544_3_gram20_left_eq box10544_3_gram20_right_eq box10544_3_gram21_checked box10544_3_gram26_checked

def box10544_3_gram18 : Tree 12 := .split 15 0xa04143106498a183814340314310403143104031431086b975a840314310 4 7 (-76510369327623) box10544_3_gram19 box10544_3_gram20
private theorem box10544_3_gram18_checked : box10544_3_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_3_gram18_run box10544_3_gram18_left_eq box10544_3_gram18_right_eq box10544_3_gram19_checked box10544_3_gram20_checked

def box10544_3_gram0 : Tree 12 := .split 18 0x4031213032109231213043103210b26565b290312130321082b6b2654391904140312130 7 8 (113378073571005) box10544_3_gram1 box10544_3_gram18
private theorem box10544_3_gram0_checked : box10544_3_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_3_start = true :=
  Tree.checkToFrom_split_eq box10544_3_gram0_run box10544_3_gram0_left_eq box10544_3_gram0_right_eq box10544_3_gram1_checked box10544_3_gram18_checked

def box10544_3 : CoherenceTree 12 := .box box10544_3_gram0

theorem box10544_3_checked : box10544_3.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10544_3_gram0)
    box10544_3_start_eq box10544_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
