module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10526_7_start : Option (Grid 12) := box10526_7_startRows.map Grid.ofRows
private theorem box10526_7_start_eq : (some (angleStart row10526Pattern row10526Cuts (206373934487043, 206743370393976))) = box10526_7_start := by decide +kernel

private def box10526_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_start.bind (run row10526Orientation.signs 5 0x6032213082a3a0833260))).map Grid.toRows)
private def box10526_7_gram0_run0 : Option (Grid 12) := box10526_7_gram0_run0Rows.map Grid.ofRows
private theorem box10526_7_gram0_run0_eq : (box10526_7_start.bind (run row10526Orientation.signs 5 0x6032213082a3a0833260)) = box10526_7_gram0_run0 := by decide +kernel

private theorem box10526_7_gram0_run : box10526_7_start.bind (run row10526Orientation.signs 5 0x6032213082a3a0833260) = box10526_7_gram0_run0 :=
  box10526_7_gram0_run0_eq

private def box10526_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box10526_7_gram0_left : Option (Grid 12) := box10526_7_gram0_leftRows.map Grid.ofRows
private theorem box10526_7_gram0_left_eq : splitChild? row10526Orientation.signs box10526_7_gram0_run0 0 0 4 7 (-113944985933378) false = box10526_7_gram0_left := by decide +kernel

private def box10526_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box10526_7_gram0_right : Option (Grid 12) := box10526_7_gram0_rightRows.map Grid.ofRows
private theorem box10526_7_gram0_right_eq : splitChild? row10526Orientation.signs box10526_7_gram0_run0 0 0 4 7 (-113944985933378) true = box10526_7_gram0_right := by decide +kernel

private def box10526_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram0_left.bind (run row10526Orientation.signs 1 0x75b4))).map Grid.toRows)
private def box10526_7_gram1_run0 : Option (Grid 12) := box10526_7_gram1_run0Rows.map Grid.ofRows
private theorem box10526_7_gram1_run0_eq : (box10526_7_gram0_left.bind (run row10526Orientation.signs 1 0x75b4)) = box10526_7_gram1_run0 := by decide +kernel

private theorem box10526_7_gram1_run : box10526_7_gram0_left.bind (run row10526Orientation.signs 1 0x75b4) = box10526_7_gram1_run0 :=
  box10526_7_gram1_run0_eq

private def box10526_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram1_run0 0 0 3 4 (89738802450903) false).map Grid.toRows)
private def box10526_7_gram1_left : Option (Grid 12) := box10526_7_gram1_leftRows.map Grid.ofRows
private theorem box10526_7_gram1_left_eq : splitChild? row10526Orientation.signs box10526_7_gram1_run0 0 0 3 4 (89738802450903) false = box10526_7_gram1_left := by decide +kernel

private def box10526_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram1_run0 0 0 3 4 (89738802450903) true).map Grid.toRows)
private def box10526_7_gram1_right : Option (Grid 12) := box10526_7_gram1_rightRows.map Grid.ofRows
private theorem box10526_7_gram1_right_eq : splitChild? row10526Orientation.signs box10526_7_gram1_run0 0 0 3 4 (89738802450903) true = box10526_7_gram1_right := by decide +kernel

private def box10526_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram1_left.bind (run row10526Orientation.signs 22 0xb374b18343802130a0414031438032606084b3746483a1838143804340314380804340314380403143804031))).map Grid.toRows)
private def box10526_7_gram2_run0 : Option (Grid 12) := box10526_7_gram2_run0Rows.map Grid.ofRows
private theorem box10526_7_gram2_run0_eq : (box10526_7_gram1_left.bind (run row10526Orientation.signs 22 0xb374b18343802130a0414031438032606084b3746483a1838143804340314380804340314380403143804031)) = box10526_7_gram2_run0 := by decide +kernel

private theorem box10526_7_gram2_run : box10526_7_gram1_left.bind (run row10526Orientation.signs 22 0xb374b18343802130a0414031438032606084b3746483a1838143804340314380804340314380403143804031) = box10526_7_gram2_run0 :=
  box10526_7_gram2_run0_eq

private def box10526_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram2_run0 0 0 4 7 (-139347666205297) false).map Grid.toRows)
private def box10526_7_gram2_left : Option (Grid 12) := box10526_7_gram2_leftRows.map Grid.ofRows
private theorem box10526_7_gram2_left_eq : splitChild? row10526Orientation.signs box10526_7_gram2_run0 0 0 4 7 (-139347666205297) false = box10526_7_gram2_left := by decide +kernel

private def box10526_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram2_run0 0 0 4 7 (-139347666205297) true).map Grid.toRows)
private def box10526_7_gram2_right : Option (Grid 12) := box10526_7_gram2_rightRows.map Grid.ofRows
private theorem box10526_7_gram2_right_eq : splitChild? row10526Orientation.signs box10526_7_gram2_run0 0 0 4 7 (-139347666205297) true = box10526_7_gram2_right := by decide +kernel

private def box10526_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174))).map Grid.toRows)
private def box10526_7_gram3_run0 : Option (Grid 12) := box10526_7_gram3_run0Rows.map Grid.ofRows
private theorem box10526_7_gram3_run0_eq : (box10526_7_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174)) = box10526_7_gram3_run0 := by decide +kernel

private theorem box10526_7_gram3_run : box10526_7_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174) = box10526_7_gram3_run0 :=
  box10526_7_gram3_run0_eq

def box10526_7_gram3 : Tree 12 := .close 3 0x83b1b374b174
private theorem box10526_7_gram3_checked : box10526_7_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_7_gram3_run (by decide +kernel)

private def box10526_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram2_right.bind (run row10526Orientation.signs 5 0x926354a793a7ba94a974))).map Grid.toRows)
private def box10526_7_gram4_run0 : Option (Grid 12) := box10526_7_gram4_run0Rows.map Grid.ofRows
private theorem box10526_7_gram4_run0_eq : (box10526_7_gram2_right.bind (run row10526Orientation.signs 5 0x926354a793a7ba94a974)) = box10526_7_gram4_run0 := by decide +kernel

private theorem box10526_7_gram4_run : box10526_7_gram2_right.bind (run row10526Orientation.signs 5 0x926354a793a7ba94a974) = box10526_7_gram4_run0 :=
  box10526_7_gram4_run0_eq

private def box10526_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram4_run0 0 0 3 4 (69104932879493) false).map Grid.toRows)
private def box10526_7_gram4_left : Option (Grid 12) := box10526_7_gram4_leftRows.map Grid.ofRows
private theorem box10526_7_gram4_left_eq : splitChild? row10526Orientation.signs box10526_7_gram4_run0 0 0 3 4 (69104932879493) false = box10526_7_gram4_left := by decide +kernel

private def box10526_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram4_run0 0 0 3 4 (69104932879493) true).map Grid.toRows)
private def box10526_7_gram4_right : Option (Grid 12) := box10526_7_gram4_rightRows.map Grid.ofRows
private theorem box10526_7_gram4_right_eq : splitChild? row10526Orientation.signs box10526_7_gram4_run0 0 0 3 4 (69104932879493) true = box10526_7_gram4_right := by decide +kernel

private def box10526_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram4_left.bind (run row10526Orientation.signs 32 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7429690b493a490a4a6946084b374b07464837083926387438143b043a043804360324380ba4032404210429693b4b0746483708340838743b043a04380434031))).map Grid.toRows)
private def box10526_7_gram5_run0 : Option (Grid 12) := box10526_7_gram5_run0Rows.map Grid.ofRows
private theorem box10526_7_gram5_run0_eq : (box10526_7_gram4_left.bind (run row10526Orientation.signs 32 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7429690b493a490a4a6946084b374b07464837083926387438143b043a043804360324380ba4032404210429693b4b0746483708340838743b043a04380434031)) = box10526_7_gram5_run0 := by decide +kernel

private def box10526_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram5_run0.bind (run row10526Orientation.signs 32 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7))).map Grid.toRows)
private def box10526_7_gram5_run32 : Option (Grid 12) := box10526_7_gram5_run32Rows.map Grid.ofRows
private theorem box10526_7_gram5_run32_eq : (box10526_7_gram5_run0.bind (run row10526Orientation.signs 32 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7)) = box10526_7_gram5_run32 := by decide +kernel

private def box10526_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram5_run32.bind (run row10526Orientation.signs 16 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380))).map Grid.toRows)
private def box10526_7_gram5_run64 : Option (Grid 12) := box10526_7_gram5_run64Rows.map Grid.ofRows
private theorem box10526_7_gram5_run64_eq : (box10526_7_gram5_run32.bind (run row10526Orientation.signs 16 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380)) = box10526_7_gram5_run64 := by decide +kernel

private theorem box10526_7_gram5_run : box10526_7_gram4_left.bind (run row10526Orientation.signs 80 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7429690b493a490a4a6946084b374b07464837083926387438143b043a043804360324380ba4032404210429693b4b0746483708340838743b043a04380434031) = box10526_7_gram5_run64 :=
  run_from_eq row10526Orientation.signs 32 48 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7429690b493a490a4a6946084b374b07464837083926387438143b043a043804360324380ba4032404210429693b4b0746483708340838743b043a04380434031 box10526_7_gram5_run0_eq (run_from_eq row10526Orientation.signs 32 16 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7 box10526_7_gram5_run32_eq (box10526_7_gram5_run64_eq))

def box10526_7_gram5 : Tree 12 := .close 80 0x20b882a6b286a2b5b2a5b0a5a69464a3b643b043a043a062506282a0b4804380a260ba40a840b240a6204210a3b74296a2b5ba94a6946084b374b07465a3648370838743b043a04360328031b48043809260ba40b240324092302130a3b753b7429690b493a490a4a6946084b374b07464837083926387438143b043a043804360324380ba4032404210429693b4b0746483708340838743b043a04380434031
private theorem box10526_7_gram5_checked : box10526_7_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_7_gram5_run (by decide +kernel)

private def box10526_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram4_right.bind (run row10526Orientation.signs 32 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba405340a3b7b9a765a354a3b043a0435062ba40a3b765a3b480ba4053b7a687a6946084b374b07464838743b643b043a043804370434031))).map Grid.toRows)
private def box10526_7_gram6_run0 : Option (Grid 12) := box10526_7_gram6_run0Rows.map Grid.ofRows
private theorem box10526_7_gram6_run0_eq : (box10526_7_gram4_right.bind (run row10526Orientation.signs 32 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba405340a3b7b9a765a354a3b043a0435062ba40a3b765a3b480ba4053b7a687a6946084b374b07464838743b643b043a043804370434031)) = box10526_7_gram6_run0 := by decide +kernel

private def box10526_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram6_run0.bind (run row10526Orientation.signs 25 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3))).map Grid.toRows)
private def box10526_7_gram6_run32 : Option (Grid 12) := box10526_7_gram6_run32Rows.map Grid.ofRows
private theorem box10526_7_gram6_run32_eq : (box10526_7_gram6_run0.bind (run row10526Orientation.signs 25 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3)) = box10526_7_gram6_run32 := by decide +kernel

private theorem box10526_7_gram6_run : box10526_7_gram4_right.bind (run row10526Orientation.signs 57 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba405340a3b7b9a765a354a3b043a0435062ba40a3b765a3b480ba4053b7a687a6946084b374b07464838743b643b043a043804370434031) = box10526_7_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 25 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba405340a3b7b9a765a354a3b043a0435062ba40a3b765a3b480ba4053b7a687a6946084b374b07464838743b643b043a043804370434031 box10526_7_gram6_run0_eq (box10526_7_gram6_run32_eq)

def box10526_7_gram6 : Tree 12 := .close 57 0xa054a043506254b054a0b48060b8a3b7a0b5b0a550b4ba94b05465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba405340a3b7b9a765a354a3b043a0435062ba40a3b765a3b480ba4053b7a687a6946084b374b07464838743b643b043a043804370434031
private theorem box10526_7_gram6_checked : box10526_7_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram6_run (by decide +kernel)

def box10526_7_gram4 : Tree 12 := .split 5 0x926354a793a7ba94a974 3 4 (69104932879493) box10526_7_gram5 box10526_7_gram6
private theorem box10526_7_gram4_checked : box10526_7_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_7_gram4_run box10526_7_gram4_left_eq box10526_7_gram4_right_eq box10526_7_gram5_checked box10526_7_gram6_checked

def box10526_7_gram2 : Tree 12 := .split 22 0xb374b18343802130a0414031438032606084b3746483a1838143804340314380804340314380403143804031 4 7 (-139347666205297) box10526_7_gram3 box10526_7_gram4
private theorem box10526_7_gram2_checked : box10526_7_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_7_gram2_run box10526_7_gram2_left_eq box10526_7_gram2_right_eq box10526_7_gram3_checked box10526_7_gram4_checked

private def box10526_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram1_right.bind (run row10526Orientation.signs 1 0xb374))).map Grid.toRows)
private def box10526_7_gram7_run0 : Option (Grid 12) := box10526_7_gram7_run0Rows.map Grid.ofRows
private theorem box10526_7_gram7_run0_eq : (box10526_7_gram1_right.bind (run row10526Orientation.signs 1 0xb374)) = box10526_7_gram7_run0 := by decide +kernel

private theorem box10526_7_gram7_run : box10526_7_gram1_right.bind (run row10526Orientation.signs 1 0xb374) = box10526_7_gram7_run0 :=
  box10526_7_gram7_run0_eq

def box10526_7_gram7 : Tree 12 := .close 1 0xb374
private theorem box10526_7_gram7_checked : box10526_7_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram7_run (by decide +kernel)

def box10526_7_gram1 : Tree 12 := .split 1 0x75b4 3 4 (89738802450903) box10526_7_gram2 box10526_7_gram7
private theorem box10526_7_gram1_checked : box10526_7_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_7_gram1_run box10526_7_gram1_left_eq box10526_7_gram1_right_eq box10526_7_gram2_checked box10526_7_gram7_checked

private def box10526_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram0_right.bind (run row10526Orientation.signs 13 0x4031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10526_7_gram8_run0 : Option (Grid 12) := box10526_7_gram8_run0Rows.map Grid.ofRows
private theorem box10526_7_gram8_run0_eq : (box10526_7_gram0_right.bind (run row10526Orientation.signs 13 0x4031438043104031438043104031438043104031438043104031)) = box10526_7_gram8_run0 := by decide +kernel

private theorem box10526_7_gram8_run : box10526_7_gram0_right.bind (run row10526Orientation.signs 13 0x4031438043104031438043104031438043104031438043104031) = box10526_7_gram8_run0 :=
  box10526_7_gram8_run0_eq

private def box10526_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram8_run0 0 0 3 4 (93671218233740) false).map Grid.toRows)
private def box10526_7_gram8_left : Option (Grid 12) := box10526_7_gram8_leftRows.map Grid.ofRows
private theorem box10526_7_gram8_left_eq : splitChild? row10526Orientation.signs box10526_7_gram8_run0 0 0 3 4 (93671218233740) false = box10526_7_gram8_left := by decide +kernel

private def box10526_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram8_run0 0 0 3 4 (93671218233740) true).map Grid.toRows)
private def box10526_7_gram8_right : Option (Grid 12) := box10526_7_gram8_rightRows.map Grid.ofRows
private theorem box10526_7_gram8_right_eq : splitChild? row10526Orientation.signs box10526_7_gram8_run0 0 0 3 4 (93671218233740) true = box10526_7_gram8_right := by decide +kernel

private def box10526_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram8_left.bind (run row10526Orientation.signs 11 0x438076914031438076b961846483a183b64381434031))).map Grid.toRows)
private def box10526_7_gram9_run0 : Option (Grid 12) := box10526_7_gram9_run0Rows.map Grid.ofRows
private theorem box10526_7_gram9_run0_eq : (box10526_7_gram8_left.bind (run row10526Orientation.signs 11 0x438076914031438076b961846483a183b64381434031)) = box10526_7_gram9_run0 := by decide +kernel

private theorem box10526_7_gram9_run : box10526_7_gram8_left.bind (run row10526Orientation.signs 11 0x438076914031438076b961846483a183b64381434031) = box10526_7_gram9_run0 :=
  box10526_7_gram9_run0_eq

private def box10526_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram9_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box10526_7_gram9_left : Option (Grid 12) := box10526_7_gram9_leftRows.map Grid.ofRows
private theorem box10526_7_gram9_left_eq : splitChild? row10526Orientation.signs box10526_7_gram9_run0 0 0 4 7 (-67545793703079) false = box10526_7_gram9_left := by decide +kernel

private def box10526_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram9_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box10526_7_gram9_right : Option (Grid 12) := box10526_7_gram9_rightRows.map Grid.ofRows
private theorem box10526_7_gram9_right_eq : splitChild? row10526Orientation.signs box10526_7_gram9_run0 0 0 4 7 (-67545793703079) true = box10526_7_gram9_right := by decide +kernel

private theorem box10526_7_gram10_run : box10526_7_gram9_left.bind (run row10526Orientation.signs 0 0x0) = box10526_7_gram9_left :=
  run_from_zero row10526Orientation.signs 0 box10526_7_gram9_left

private def box10526_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram9_left 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box10526_7_gram10_left : Option (Grid 12) := box10526_7_gram10_leftRows.map Grid.ofRows
private theorem box10526_7_gram10_left_eq : splitChild? row10526Orientation.signs box10526_7_gram9_left 0 0 4 7 (-90745389818229) false = box10526_7_gram10_left := by decide +kernel

private def box10526_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram9_left 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box10526_7_gram10_right : Option (Grid 12) := box10526_7_gram10_rightRows.map Grid.ofRows
private theorem box10526_7_gram10_right_eq : splitChild? row10526Orientation.signs box10526_7_gram9_left 0 0 4 7 (-90745389818229) true = box10526_7_gram10_right := by decide +kernel

private def box10526_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram10_left.bind (run row10526Orientation.signs 8 0xb073a04153b754a775b4a974b374a174))).map Grid.toRows)
private def box10526_7_gram11_run0 : Option (Grid 12) := box10526_7_gram11_run0Rows.map Grid.ofRows
private theorem box10526_7_gram11_run0_eq : (box10526_7_gram10_left.bind (run row10526Orientation.signs 8 0xb073a04153b754a775b4a974b374a174)) = box10526_7_gram11_run0 := by decide +kernel

private theorem box10526_7_gram11_run : box10526_7_gram10_left.bind (run row10526Orientation.signs 8 0xb073a04153b754a775b4a974b374a174) = box10526_7_gram11_run0 :=
  box10526_7_gram11_run0_eq

private def box10526_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram11_run0 0 0 3 4 (70545787231155) false).map Grid.toRows)
private def box10526_7_gram11_left : Option (Grid 12) := box10526_7_gram11_leftRows.map Grid.ofRows
private theorem box10526_7_gram11_left_eq : splitChild? row10526Orientation.signs box10526_7_gram11_run0 0 0 3 4 (70545787231155) false = box10526_7_gram11_left := by decide +kernel

private def box10526_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram11_run0 0 0 3 4 (70545787231155) true).map Grid.toRows)
private def box10526_7_gram11_right : Option (Grid 12) := box10526_7_gram11_rightRows.map Grid.ofRows
private theorem box10526_7_gram11_right_eq : splitChild? row10526Orientation.signs box10526_7_gram11_run0 0 0 3 4 (70545787231155) true = box10526_7_gram11_right := by decide +kernel

private def box10526_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram11_left.bind (run row10526Orientation.signs 32 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b240324053a8a397429693769374b074a0747083647392638743b0438043704360327691438092603260421093a491a490a4a6946184608464834083a1438143a0438043))).map Grid.toRows)
private def box10526_7_gram12_run0 : Option (Grid 12) := box10526_7_gram12_run0Rows.map Grid.ofRows
private theorem box10526_7_gram12_run0_eq : (box10526_7_gram11_left.bind (run row10526Orientation.signs 32 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b240324053a8a397429693769374b074a0747083647392638743b0438043704360327691438092603260421093a491a490a4a6946184608464834083a1438143a0438043)) = box10526_7_gram12_run0 := by decide +kernel

private def box10526_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram12_run0.bind (run row10526Orientation.signs 26 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b2403240))).map Grid.toRows)
private def box10526_7_gram12_run32 : Option (Grid 12) := box10526_7_gram12_run32Rows.map Grid.ofRows
private theorem box10526_7_gram12_run32_eq : (box10526_7_gram12_run0.bind (run row10526Orientation.signs 26 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b2403240)) = box10526_7_gram12_run32 := by decide +kernel

private theorem box10526_7_gram12_run : box10526_7_gram11_left.bind (run row10526Orientation.signs 58 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b240324053a8a397429693769374b074a0747083647392638743b0438043704360327691438092603260421093a491a490a4a6946184608464834083a1438143a0438043) = box10526_7_gram12_run32 :=
  run_from_eq row10526Orientation.signs 32 26 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b240324053a8a397429693769374b074a0747083647392638743b0438043704360327691438092603260421093a491a490a4a6946184608464834083a1438143a0438043 box10526_7_gram12_run0_eq (box10526_7_gram12_run32_eq)

def box10526_7_gram12 : Tree 12 := .close 58 0xb0a550b454a3ba43b043a04353625062b34242a042603240a2b5b2a5ba94608465a3a2634263a6436032438064707640b240324053a8a397429693769374b074a0747083647392638743b0438043704360327691438092603260421093a491a490a4a6946184608464834083a1438143a0438043
private theorem box10526_7_gram12_checked : box10526_7_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box10526_7_gram12_run (by decide +kernel)

private def box10526_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram11_right.bind (run row10526Orientation.signs 8 0xba40b0436043b3746483a04380434031))).map Grid.toRows)
private def box10526_7_gram13_run0 : Option (Grid 12) := box10526_7_gram13_run0Rows.map Grid.ofRows
private theorem box10526_7_gram13_run0_eq : (box10526_7_gram11_right.bind (run row10526Orientation.signs 8 0xba40b0436043b3746483a04380434031)) = box10526_7_gram13_run0 := by decide +kernel

private theorem box10526_7_gram13_run : box10526_7_gram11_right.bind (run row10526Orientation.signs 8 0xba40b0436043b3746483a04380434031) = box10526_7_gram13_run0 :=
  box10526_7_gram13_run0_eq

private def box10526_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram13_run0 0 0 4 7 (-102345187875804) false).map Grid.toRows)
private def box10526_7_gram13_left : Option (Grid 12) := box10526_7_gram13_leftRows.map Grid.ofRows
private theorem box10526_7_gram13_left_eq : splitChild? row10526Orientation.signs box10526_7_gram13_run0 0 0 4 7 (-102345187875804) false = box10526_7_gram13_left := by decide +kernel

private def box10526_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram13_run0 0 0 4 7 (-102345187875804) true).map Grid.toRows)
private def box10526_7_gram13_right : Option (Grid 12) := box10526_7_gram13_rightRows.map Grid.ofRows
private theorem box10526_7_gram13_right_eq : splitChild? row10526Orientation.signs box10526_7_gram13_run0 0 0 4 7 (-102345187875804) true = box10526_7_gram13_right := by decide +kernel

private def box10526_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram13_left.bind (run row10526Orientation.signs 32 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba9465a3506253a8a3b7b9a7ba9465a3a84053a8a3b7b9a7ba94a043a840a3b7b9a790a4ba94b183a043a3b753b7b9a795a754a775b4ba94a694ba74a974b374a174))).map Grid.toRows)
private def box10526_7_gram14_run0 : Option (Grid 12) := box10526_7_gram14_run0Rows.map Grid.ofRows
private theorem box10526_7_gram14_run0_eq : (box10526_7_gram13_left.bind (run row10526Orientation.signs 32 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba9465a3506253a8a3b7b9a7ba9465a3a84053a8a3b7b9a7ba94a043a840a3b7b9a790a4ba94b183a043a3b753b7b9a795a754a775b4ba94a694ba74a974b374a174)) = box10526_7_gram14_run0 := by decide +kernel

private def box10526_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram14_run0.bind (run row10526Orientation.signs 32 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba94))).map Grid.toRows)
private def box10526_7_gram14_run32 : Option (Grid 12) := box10526_7_gram14_run32Rows.map Grid.ofRows
private theorem box10526_7_gram14_run32_eq : (box10526_7_gram14_run0.bind (run row10526Orientation.signs 32 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba94)) = box10526_7_gram14_run32 := by decide +kernel

private def box10526_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram14_run32.bind (run row10526Orientation.signs 27 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9))).map Grid.toRows)
private def box10526_7_gram14_run64 : Option (Grid 12) := box10526_7_gram14_run64Rows.map Grid.ofRows
private theorem box10526_7_gram14_run64_eq : (box10526_7_gram14_run32.bind (run row10526Orientation.signs 27 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9)) = box10526_7_gram14_run64 := by decide +kernel

private theorem box10526_7_gram14_run : box10526_7_gram13_left.bind (run row10526Orientation.signs 91 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba9465a3506253a8a3b7b9a7ba9465a3a84053a8a3b7b9a7ba94a043a840a3b7b9a790a4ba94b183a043a3b753b7b9a795a754a775b4ba94a694ba74a974b374a174) = box10526_7_gram14_run64 :=
  run_from_eq row10526Orientation.signs 32 59 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba9465a3506253a8a3b7b9a7ba9465a3a84053a8a3b7b9a7ba94a043a840a3b7b9a790a4ba94b183a043a3b753b7b9a795a754a775b4ba94a694ba74a974b374a174 box10526_7_gram14_run0_eq (run_from_eq row10526Orientation.signs 32 27 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba94 box10526_7_gram14_run32_eq (box10526_7_gram14_run64_eq))

private def box10526_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram14_run64 0 0 3 4 (82108502732447) false).map Grid.toRows)
private def box10526_7_gram14_left : Option (Grid 12) := box10526_7_gram14_leftRows.map Grid.ofRows
private theorem box10526_7_gram14_left_eq : splitChild? row10526Orientation.signs box10526_7_gram14_run64 0 0 3 4 (82108502732447) false = box10526_7_gram14_left := by decide +kernel

private def box10526_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram14_run64 0 0 3 4 (82108502732447) true).map Grid.toRows)
private def box10526_7_gram14_right : Option (Grid 12) := box10526_7_gram14_rightRows.map Grid.ofRows
private theorem box10526_7_gram14_right_eq : splitChild? row10526Orientation.signs box10526_7_gram14_run64 0 0 3 4 (82108502732447) true = box10526_7_gram14_right := by decide +kernel

private def box10526_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram14_left.bind (run row10526Orientation.signs 6 0xa05454a3a043506254b0b480))).map Grid.toRows)
private def box10526_7_gram15_run0 : Option (Grid 12) := box10526_7_gram15_run0Rows.map Grid.ofRows
private theorem box10526_7_gram15_run0_eq : (box10526_7_gram14_left.bind (run row10526Orientation.signs 6 0xa05454a3a043506254b0b480)) = box10526_7_gram15_run0 := by decide +kernel

private theorem box10526_7_gram15_run : box10526_7_gram14_left.bind (run row10526Orientation.signs 6 0xa05454a3a043506254b0b480) = box10526_7_gram15_run0 :=
  box10526_7_gram15_run0_eq

def box10526_7_gram15 : Tree 12 := .close 6 0xa05454a3a043506254b0b480
private theorem box10526_7_gram15_checked : box10526_7_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box10526_7_gram15_run (by decide +kernel)

private def box10526_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram14_right.bind (run row10526Orientation.signs 9 0xa05454a3a0435062403154b0b480a3405340))).map Grid.toRows)
private def box10526_7_gram16_run0 : Option (Grid 12) := box10526_7_gram16_run0Rows.map Grid.ofRows
private theorem box10526_7_gram16_run0_eq : (box10526_7_gram14_right.bind (run row10526Orientation.signs 9 0xa05454a3a0435062403154b0b480a3405340)) = box10526_7_gram16_run0 := by decide +kernel

private theorem box10526_7_gram16_run : box10526_7_gram14_right.bind (run row10526Orientation.signs 9 0xa05454a3a0435062403154b0b480a3405340) = box10526_7_gram16_run0 :=
  box10526_7_gram16_run0_eq

def box10526_7_gram16 : Tree 12 := .close 9 0xa05454a3a0435062403154b0b480a3405340
private theorem box10526_7_gram16_checked : box10526_7_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram16_run (by decide +kernel)

def box10526_7_gram14 : Tree 12 := .split 91 0x60b8a3b7a0b5b0a553b450b4ba9465a354a3a0435062b691b480b3405340a3b7b9a7b0a550b491a4ba9465a354a35062b480534050b9b0a565a354a350625340ba9465a354a3a143a04350625340a3b7b9a765a354a350625340ba9465a354a350625340a3b7b9a7ba9465a350625340a3b7b9a7ba9465a3506253a8a3b7b9a7ba9465a3a84053a8a3b7b9a7ba94a043a840a3b7b9a790a4ba94b183a043a3b753b7b9a795a754a775b4ba94a694ba74a974b374a174 3 4 (82108502732447) box10526_7_gram15 box10526_7_gram16
private theorem box10526_7_gram14_checked : box10526_7_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box10526_7_gram14_run box10526_7_gram14_left_eq box10526_7_gram14_right_eq box10526_7_gram15_checked box10526_7_gram16_checked

private def box10526_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram13_right.bind (run row10526Orientation.signs 8 0x9263769193a491a4ba74a974a374a174))).map Grid.toRows)
private def box10526_7_gram17_run0 : Option (Grid 12) := box10526_7_gram17_run0Rows.map Grid.ofRows
private theorem box10526_7_gram17_run0_eq : (box10526_7_gram13_right.bind (run row10526Orientation.signs 8 0x9263769193a491a4ba74a974a374a174)) = box10526_7_gram17_run0 := by decide +kernel

private theorem box10526_7_gram17_run : box10526_7_gram13_right.bind (run row10526Orientation.signs 8 0x9263769193a491a4ba74a974a374a174) = box10526_7_gram17_run0 :=
  box10526_7_gram17_run0_eq

private def box10526_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram17_run0 0 0 3 4 (82108502732447) false).map Grid.toRows)
private def box10526_7_gram17_left : Option (Grid 12) := box10526_7_gram17_leftRows.map Grid.ofRows
private theorem box10526_7_gram17_left_eq : splitChild? row10526Orientation.signs box10526_7_gram17_run0 0 0 3 4 (82108502732447) false = box10526_7_gram17_left := by decide +kernel

private def box10526_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram17_run0 0 0 3 4 (82108502732447) true).map Grid.toRows)
private def box10526_7_gram17_right : Option (Grid 12) := box10526_7_gram17_rightRows.map Grid.ofRows
private theorem box10526_7_gram17_right_eq : splitChild? row10526Orientation.signs box10526_7_gram17_run0 0 0 3 4 (82108502732447) true = box10526_7_gram17_right := by decide +kernel

private def box10526_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram17_left.bind (run row10526Orientation.signs 20 0xb4204296b2a59263423132906470a2609260421090a4a6949374b074a07460746483a04370434031))).map Grid.toRows)
private def box10526_7_gram18_run0 : Option (Grid 12) := box10526_7_gram18_run0Rows.map Grid.ofRows
private theorem box10526_7_gram18_run0_eq : (box10526_7_gram17_left.bind (run row10526Orientation.signs 20 0xb4204296b2a59263423132906470a2609260421090a4a6949374b074a07460746483a04370434031)) = box10526_7_gram18_run0 := by decide +kernel

private theorem box10526_7_gram18_run : box10526_7_gram17_left.bind (run row10526Orientation.signs 20 0xb4204296b2a59263423132906470a2609260421090a4a6949374b074a07460746483a04370434031) = box10526_7_gram18_run0 :=
  box10526_7_gram18_run0_eq

def box10526_7_gram18 : Tree 12 := .close 20 0xb4204296b2a59263423132906470a2609260421090a4a6949374b074a07460746483a04370434031
private theorem box10526_7_gram18_checked : box10526_7_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box10526_7_gram18_run (by decide +kernel)

private def box10526_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram17_right.bind (run row10526Orientation.signs 29 0xb2a5a263b240324063204276a694608442a3726376914231329064706170923072304210a39790a46184937481437143b043a043804370434031))).map Grid.toRows)
private def box10526_7_gram19_run0 : Option (Grid 12) := box10526_7_gram19_run0Rows.map Grid.ofRows
private theorem box10526_7_gram19_run0_eq : (box10526_7_gram17_right.bind (run row10526Orientation.signs 29 0xb2a5a263b240324063204276a694608442a3726376914231329064706170923072304210a39790a46184937481437143b043a043804370434031)) = box10526_7_gram19_run0 := by decide +kernel

private theorem box10526_7_gram19_run : box10526_7_gram17_right.bind (run row10526Orientation.signs 29 0xb2a5a263b240324063204276a694608442a3726376914231329064706170923072304210a39790a46184937481437143b043a043804370434031) = box10526_7_gram19_run0 :=
  box10526_7_gram19_run0_eq

def box10526_7_gram19 : Tree 12 := .close 29 0xb2a5a263b240324063204276a694608442a3726376914231329064706170923072304210a39790a46184937481437143b043a043804370434031
private theorem box10526_7_gram19_checked : box10526_7_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram19_run (by decide +kernel)

def box10526_7_gram17 : Tree 12 := .split 8 0x9263769193a491a4ba74a974a374a174 3 4 (82108502732447) box10526_7_gram18 box10526_7_gram19
private theorem box10526_7_gram17_checked : box10526_7_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box10526_7_gram17_run box10526_7_gram17_left_eq box10526_7_gram17_right_eq box10526_7_gram18_checked box10526_7_gram19_checked

def box10526_7_gram13 : Tree 12 := .split 8 0xba40b0436043b3746483a04380434031 4 7 (-102345187875804) box10526_7_gram14 box10526_7_gram17
private theorem box10526_7_gram13_checked : box10526_7_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box10526_7_gram13_run box10526_7_gram13_left_eq box10526_7_gram13_right_eq box10526_7_gram14_checked box10526_7_gram17_checked

def box10526_7_gram11 : Tree 12 := .split 8 0xb073a04153b754a775b4a974b374a174 3 4 (70545787231155) box10526_7_gram12 box10526_7_gram13
private theorem box10526_7_gram11_checked : box10526_7_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_7_gram11_run box10526_7_gram11_left_eq box10526_7_gram11_right_eq box10526_7_gram12_checked box10526_7_gram13_checked

private def box10526_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram10_right.bind (run row10526Orientation.signs 5 0x769191a4ba94a974a174))).map Grid.toRows)
private def box10526_7_gram20_run0 : Option (Grid 12) := box10526_7_gram20_run0Rows.map Grid.ofRows
private theorem box10526_7_gram20_run0_eq : (box10526_7_gram10_right.bind (run row10526Orientation.signs 5 0x769191a4ba94a974a174)) = box10526_7_gram20_run0 := by decide +kernel

private theorem box10526_7_gram20_run : box10526_7_gram10_right.bind (run row10526Orientation.signs 5 0x769191a4ba94a974a174) = box10526_7_gram20_run0 :=
  box10526_7_gram20_run0_eq

private def box10526_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram20_run0 0 0 3 4 (70545787231155) false).map Grid.toRows)
private def box10526_7_gram20_left : Option (Grid 12) := box10526_7_gram20_leftRows.map Grid.ofRows
private theorem box10526_7_gram20_left_eq : splitChild? row10526Orientation.signs box10526_7_gram20_run0 0 0 3 4 (70545787231155) false = box10526_7_gram20_left := by decide +kernel

private def box10526_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_7_gram20_run0 0 0 3 4 (70545787231155) true).map Grid.toRows)
private def box10526_7_gram20_right : Option (Grid 12) := box10526_7_gram20_rightRows.map Grid.ofRows
private theorem box10526_7_gram20_right_eq : splitChild? row10526Orientation.signs box10526_7_gram20_run0 0 0 3 4 (70545787231155) true = box10526_7_gram20_right := by decide +kernel

private def box10526_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram20_left.bind (run row10526Orientation.signs 8 0x40864076607464834083607376437043))).map Grid.toRows)
private def box10526_7_gram21_run0 : Option (Grid 12) := box10526_7_gram21_run0Rows.map Grid.ofRows
private theorem box10526_7_gram21_run0_eq : (box10526_7_gram20_left.bind (run row10526Orientation.signs 8 0x40864076607464834083607376437043)) = box10526_7_gram21_run0 := by decide +kernel

private theorem box10526_7_gram21_run : box10526_7_gram20_left.bind (run row10526Orientation.signs 8 0x40864076607464834083607376437043) = box10526_7_gram21_run0 :=
  box10526_7_gram21_run0_eq

def box10526_7_gram21 : Tree 12 := .close 8 0x40864076607464834083607376437043
private theorem box10526_7_gram21_checked : box10526_7_gram21.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box10526_7_gram21_run (by decide +kernel)

private def box10526_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram20_right.bind (run row10526Orientation.signs 32 0xb420b2a5a26342634231b2403240213042766374b07472637643769142316470617032602130632042104296a6946174607470636032769164706170326076402130632061746074718392638743603276916470617032608740618460746483b073714370434031))).map Grid.toRows)
private def box10526_7_gram22_run0 : Option (Grid 12) := box10526_7_gram22_run0Rows.map Grid.ofRows
private theorem box10526_7_gram22_run0_eq : (box10526_7_gram20_right.bind (run row10526Orientation.signs 32 0xb420b2a5a26342634231b2403240213042766374b07472637643769142316470617032602130632042104296a6946174607470636032769164706170326076402130632061746074718392638743603276916470617032608740618460746483b073714370434031)) = box10526_7_gram22_run0 := by decide +kernel

private def box10526_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram22_run0.bind (run row10526Orientation.signs 20 0xb420b2a5a26342634231b2403240213042766374b074726376437691423164706170326021306320))).map Grid.toRows)
private def box10526_7_gram22_run32 : Option (Grid 12) := box10526_7_gram22_run32Rows.map Grid.ofRows
private theorem box10526_7_gram22_run32_eq : (box10526_7_gram22_run0.bind (run row10526Orientation.signs 20 0xb420b2a5a26342634231b2403240213042766374b074726376437691423164706170326021306320)) = box10526_7_gram22_run32 := by decide +kernel

private theorem box10526_7_gram22_run : box10526_7_gram20_right.bind (run row10526Orientation.signs 52 0xb420b2a5a26342634231b2403240213042766374b07472637643769142316470617032602130632042104296a6946174607470636032769164706170326076402130632061746074718392638743603276916470617032608740618460746483b073714370434031) = box10526_7_gram22_run32 :=
  run_from_eq row10526Orientation.signs 32 20 0xb420b2a5a26342634231b2403240213042766374b07472637643769142316470617032602130632042104296a6946174607470636032769164706170326076402130632061746074718392638743603276916470617032608740618460746483b073714370434031 box10526_7_gram22_run0_eq (box10526_7_gram22_run32_eq)

def box10526_7_gram22 : Tree 12 := .close 52 0xb420b2a5a26342634231b2403240213042766374b07472637643769142316470617032602130632042104296a6946174607470636032769164706170326076402130632061746074718392638743603276916470617032608740618460746483b073714370434031
private theorem box10526_7_gram22_checked : box10526_7_gram22.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram22_run (by decide +kernel)

def box10526_7_gram20 : Tree 12 := .split 5 0x769191a4ba94a974a174 3 4 (70545787231155) box10526_7_gram21 box10526_7_gram22
private theorem box10526_7_gram20_checked : box10526_7_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_7_gram20_run box10526_7_gram20_left_eq box10526_7_gram20_right_eq box10526_7_gram21_checked box10526_7_gram22_checked

def box10526_7_gram10 : Tree 12 := .split 0 0x0 4 7 (-90745389818229) box10526_7_gram11 box10526_7_gram20
private theorem box10526_7_gram10_checked : box10526_7_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_7_gram10_run box10526_7_gram10_left_eq box10526_7_gram10_right_eq box10526_7_gram11_checked box10526_7_gram20_checked

private def box10526_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram9_right.bind (run row10526Orientation.signs 18 0x60747064647360737643769140316470617074a943b8a974b37460746073706376437043))).map Grid.toRows)
private def box10526_7_gram23_run0 : Option (Grid 12) := box10526_7_gram23_run0Rows.map Grid.ofRows
private theorem box10526_7_gram23_run0_eq : (box10526_7_gram9_right.bind (run row10526Orientation.signs 18 0x60747064647360737643769140316470617074a943b8a974b37460746073706376437043)) = box10526_7_gram23_run0 := by decide +kernel

private theorem box10526_7_gram23_run : box10526_7_gram9_right.bind (run row10526Orientation.signs 18 0x60747064647360737643769140316470617074a943b8a974b37460746073706376437043) = box10526_7_gram23_run0 :=
  box10526_7_gram23_run0_eq

def box10526_7_gram23 : Tree 12 := .close 18 0x60747064647360737643769140316470617074a943b8a974b37460746073706376437043
private theorem box10526_7_gram23_checked : box10526_7_gram23.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram23_run (by decide +kernel)

def box10526_7_gram9 : Tree 12 := .split 11 0x438076914031438076b961846483a183b64381434031 4 7 (-67545793703079) box10526_7_gram10 box10526_7_gram23
private theorem box10526_7_gram9_checked : box10526_7_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_7_gram9_run box10526_7_gram9_left_eq box10526_7_gram9_right_eq box10526_7_gram10_checked box10526_7_gram23_checked

private def box10526_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram8_right.bind (run row10526Orientation.signs 32 0x60848043603240316480324064204310428660848043643260324231403182403240213064204310824380434231403142a03240213043106084a043804342314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310))).map Grid.toRows)
private def box10526_7_gram24_run0 : Option (Grid 12) := box10526_7_gram24_run0Rows.map Grid.ofRows
private theorem box10526_7_gram24_run0_eq : (box10526_7_gram8_right.bind (run row10526Orientation.signs 32 0x60848043603240316480324064204310428660848043643260324231403182403240213064204310824380434231403142a03240213043106084a043804342314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310)) = box10526_7_gram24_run0 := by decide +kernel

private def box10526_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_7_gram24_run0.bind (run row10526Orientation.signs 21 0x608480436032403164803240642043104286608480436432603242314031824032402130642043108243))).map Grid.toRows)
private def box10526_7_gram24_run32 : Option (Grid 12) := box10526_7_gram24_run32Rows.map Grid.ofRows
private theorem box10526_7_gram24_run32_eq : (box10526_7_gram24_run0.bind (run row10526Orientation.signs 21 0x608480436032403164803240642043104286608480436432603242314031824032402130642043108243)) = box10526_7_gram24_run32 := by decide +kernel

private theorem box10526_7_gram24_run : box10526_7_gram8_right.bind (run row10526Orientation.signs 53 0x60848043603240316480324064204310428660848043643260324231403182403240213064204310824380434231403142a03240213043106084a043804342314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310) = box10526_7_gram24_run32 :=
  run_from_eq row10526Orientation.signs 32 21 0x60848043603240316480324064204310428660848043643260324231403182403240213064204310824380434231403142a03240213043106084a043804342314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310 box10526_7_gram24_run0_eq (box10526_7_gram24_run32_eq)

def box10526_7_gram24 : Tree 12 := .close 53 0x60848043603240316480324064204310428660848043643260324231403182403240213064204310824380434231403142a03240213043106084a043804342314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310
private theorem box10526_7_gram24_checked : box10526_7_gram24.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_7_gram24_run (by decide +kernel)

def box10526_7_gram8 : Tree 12 := .split 13 0x4031438043104031438043104031438043104031438043104031 3 4 (93671218233740) box10526_7_gram9 box10526_7_gram24
private theorem box10526_7_gram8_checked : box10526_7_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_7_gram8_run box10526_7_gram8_left_eq box10526_7_gram8_right_eq box10526_7_gram9_checked box10526_7_gram24_checked

def box10526_7_gram0 : Tree 12 := .split 5 0x6032213082a3a0833260 4 7 (-113944985933378) box10526_7_gram1 box10526_7_gram8
private theorem box10526_7_gram0_checked : box10526_7_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_7_start = true :=
  Tree.checkToFrom_split_eq box10526_7_gram0_run box10526_7_gram0_left_eq box10526_7_gram0_right_eq box10526_7_gram1_checked box10526_7_gram8_checked

def box10526_7 : CoherenceTree 12 := .box box10526_7_gram0

theorem box10526_7_checked : box10526_7.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10526_7_gram0)
    box10526_7_start_eq box10526_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
