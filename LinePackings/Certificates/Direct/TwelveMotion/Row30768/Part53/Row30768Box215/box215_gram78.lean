module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

/-! # Motion replay on coherence interval 215
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box215_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram68_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box215_gram78_run0 : Option (Grid 12) := box215_gram78_run0Rows.map Grid.ofRows
private theorem box215_gram78_run0_eq : (box215_gram68_right.bind (run (encodedSigns sides) 1 0x9853)) = box215_gram78_run0 := by decide +kernel

private theorem box215_gram78_run : box215_gram68_right.bind (run (encodedSigns sides) 1 0x9853) = box215_gram78_run0 :=
  box215_gram78_run0_eq

private def box215_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram78_run0 0 0 1 3 (91752207578075) false).map Grid.toRows)
private def box215_gram78_left : Option (Grid 12) := box215_gram78_leftRows.map Grid.ofRows
private theorem box215_gram78_left_eq : splitChild? (encodedSigns sides) box215_gram78_run0 0 0 1 3 (91752207578075) false = box215_gram78_left := by decide +kernel

private def box215_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram78_run0 0 0 1 3 (91752207578075) true).map Grid.toRows)
private def box215_gram78_right : Option (Grid 12) := box215_gram78_rightRows.map Grid.ofRows
private theorem box215_gram78_right_eq : splitChild? (encodedSigns sides) box215_gram78_run0 0 0 1 3 (91752207578075) true = box215_gram78_right := by decide +kernel

private def box215_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box215_gram79_run0 : Option (Grid 12) := box215_gram79_run0Rows.map Grid.ofRows
private theorem box215_gram79_run0_eq : (box215_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box215_gram79_run0 := by decide +kernel

private theorem box215_gram79_run : box215_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box215_gram79_run0 :=
  box215_gram79_run0_eq

private def box215_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram79_run0 0 0 3 5 (-81735334629239) false).map Grid.toRows)
private def box215_gram79_left : Option (Grid 12) := box215_gram79_leftRows.map Grid.ofRows
private theorem box215_gram79_left_eq : splitChild? (encodedSigns sides) box215_gram79_run0 0 0 3 5 (-81735334629239) false = box215_gram79_left := by decide +kernel

private def box215_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram79_run0 0 0 3 5 (-81735334629239) true).map Grid.toRows)
private def box215_gram79_right : Option (Grid 12) := box215_gram79_rightRows.map Grid.ofRows
private theorem box215_gram79_right_eq : splitChild? (encodedSigns sides) box215_gram79_run0 0 0 3 5 (-81735334629239) true = box215_gram79_right := by decide +kernel

private def box215_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a664316381a750918398538153a0535031))).map Grid.toRows)
private def box215_gram80_run0 : Option (Grid 12) := box215_gram80_run0Rows.map Grid.ofRows
private theorem box215_gram80_run0_eq : (box215_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a664316381a750918398538153a0535031)) = box215_gram80_run0 := by decide +kernel

private def box215_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram80_run0.bind (run (encodedSigns sides) 3 0x43a6643143a6))).map Grid.toRows)
private def box215_gram80_run8 : Option (Grid 12) := box215_gram80_run8Rows.map Grid.ofRows
private theorem box215_gram80_run8_eq : (box215_gram80_run0.bind (run (encodedSigns sides) 3 0x43a6643143a6)) = box215_gram80_run8 := by decide +kernel

private theorem box215_gram80_run : box215_gram79_left.bind (run (encodedSigns sides) 11 0x43a6643143a664316381a750918398538153a0535031) = box215_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x43a6643143a664316381a750918398538153a0535031 box215_gram80_run0_eq (box215_gram80_run8_eq)

private def box215_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram80_run8 0 0 1 3 (81097781354069) false).map Grid.toRows)
private def box215_gram80_left : Option (Grid 12) := box215_gram80_leftRows.map Grid.ofRows
private theorem box215_gram80_left_eq : splitChild? (encodedSigns sides) box215_gram80_run8 0 0 1 3 (81097781354069) false = box215_gram80_left := by decide +kernel

private def box215_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram80_run8 0 0 1 3 (81097781354069) true).map Grid.toRows)
private def box215_gram80_right : Option (Grid 12) := box215_gram80_rightRows.map Grid.ofRows
private theorem box215_gram80_right_eq : splitChild? (encodedSigns sides) box215_gram80_run8 0 0 1 3 (81097781354069) true = box215_gram80_right := by decide +kernel

private def box215_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram80_left.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310))).map Grid.toRows)
private def box215_gram81_run0 : Option (Grid 12) := box215_gram81_run0Rows.map Grid.ofRows
private theorem box215_gram81_run0_eq : (box215_gram80_left.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310)) = box215_gram81_run0 := by decide +kernel

private def box215_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram81_run0.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a4))).map Grid.toRows)
private def box215_gram81_run8 : Option (Grid 12) := box215_gram81_run8Rows.map Grid.ofRows
private theorem box215_gram81_run8_eq : (box215_gram81_run0.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a4)) = box215_gram81_run8 := by decide +kernel

private def box215_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram81_run8.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731))).map Grid.toRows)
private def box215_gram81_run16 : Option (Grid 12) := box215_gram81_run16Rows.map Grid.ofRows
private theorem box215_gram81_run16_eq : (box215_gram81_run8.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731)) = box215_gram81_run16 := by decide +kernel

private def box215_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram81_run16.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a471547082873175316431))).map Grid.toRows)
private def box215_gram81_run24 : Option (Grid 12) := box215_gram81_run24Rows.map Grid.ofRows
private theorem box215_gram81_run24_eq : (box215_gram81_run16.bind (run (encodedSigns sides) 8 0x7041703140313170713043a673a471547082873175316431)) = box215_gram81_run24 := by decide +kernel

private def box215_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram81_run24.bind (run (encodedSigns sides) 4 0x7041703140313170))).map Grid.toRows)
private def box215_gram81_run32 : Option (Grid 12) := box215_gram81_run32Rows.map Grid.ofRows
private theorem box215_gram81_run32_eq : (box215_gram81_run24.bind (run (encodedSigns sides) 4 0x7041703140313170)) = box215_gram81_run32 := by decide +kernel

private theorem box215_gram81_run : box215_gram80_left.bind (run (encodedSigns sides) 36 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310) = box215_gram81_run32 :=
  run_from_eq (encodedSigns sides) 8 28 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310 box215_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 20 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a4 box215_gram81_run8_eq (run_from_eq (encodedSigns sides) 8 12 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731 box215_gram81_run16_eq (run_from_eq (encodedSigns sides) 8 4 0x7041703140313170713043a673a471547082873175316431 box215_gram81_run24_eq (box215_gram81_run32_eq))))

def box215_gram81 : Tree 12 := .close 36 0x7041703140313170713043a673a4715470828731753164317540731043a673a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310
private theorem box215_gram81_checked : box215_gram81.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram80_left = true :=
  Tree.checkToFrom_close_eq box215_gram81_run (by decide +kernel)

private def box215_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram80_right.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box215_gram82_run0 : Option (Grid 12) := box215_gram82_run0Rows.map Grid.ofRows
private theorem box215_gram82_run0_eq : (box215_gram80_right.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a490838153805363814351a73164315031a13073106310)) = box215_gram82_run0 := by decide +kernel

private def box215_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram82_run0.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a4908381538053))).map Grid.toRows)
private def box215_gram82_run8 : Option (Grid 12) := box215_gram82_run8Rows.map Grid.ofRows
private theorem box215_gram82_run8_eq : (box215_gram82_run0.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a4908381538053)) = box215_gram82_run8 := by decide +kernel

private def box215_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram82_run8.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a67082))).map Grid.toRows)
private def box215_gram82_run16 : Option (Grid 12) := box215_gram82_run16Rows.map Grid.ofRows
private theorem box215_gram82_run16_eq : (box215_gram82_run8.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a67082)) = box215_gram82_run16 := by decide +kernel

private def box215_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram82_run16.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031))).map Grid.toRows)
private def box215_gram82_run24 : Option (Grid 12) := box215_gram82_run24Rows.map Grid.ofRows
private theorem box215_gram82_run24_eq : (box215_gram82_run16.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793708287314031)) = box215_gram82_run24 := by decide +kernel

private def box215_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram82_run24.bind (run (encodedSigns sides) 6 0x74a3a793a9537310a5747154))).map Grid.toRows)
private def box215_gram82_run32 : Option (Grid 12) := box215_gram82_run32Rows.map Grid.ofRows
private theorem box215_gram82_run32_eq : (box215_gram82_run24.bind (run (encodedSigns sides) 6 0x74a3a793a9537310a5747154)) = box215_gram82_run32 := by decide +kernel

private theorem box215_gram82_run : box215_gram80_right.bind (run (encodedSigns sides) 38 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a490838153805363814351a73164315031a13073106310) = box215_gram82_run32 :=
  run_from_eq (encodedSigns sides) 8 30 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a490838153805363814351a73164315031a13073106310 box215_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 22 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a4908381538053 box215_gram82_run8_eq (run_from_eq (encodedSigns sides) 8 14 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a67082 box215_gram82_run16_eq (run_from_eq (encodedSigns sides) 8 6 0x74a3a793a9537310a57471547082a731759075408793708287314031 box215_gram82_run24_eq (box215_gram82_run32_eq))))

def box215_gram82 : Tree 12 := .close 38 0x74a3a793a9537310a57471547082a731759075408793708287314031731073a47154a1437590754043a6708287316431403143a673a490838153805363814351a73164315031a13073106310
private theorem box215_gram82_checked : box215_gram82.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram80_right = true :=
  Tree.checkToFrom_close_eq box215_gram82_run (by decide +kernel)

def box215_gram80 : Tree 12 := .split 11 0x43a6643143a664316381a750918398538153a0535031 1 3 (81097781354069) box215_gram81 box215_gram82
private theorem box215_gram80_checked : box215_gram80.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram79_left = true :=
  Tree.checkToFrom_split_eq box215_gram80_run box215_gram80_left_eq box215_gram80_right_eq box215_gram81_checked box215_gram82_checked

private def box215_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram79_right.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a790759091839083a95398538153a05380534351))).map Grid.toRows)
private def box215_gram83_run0 : Option (Grid 12) := box215_gram83_run0Rows.map Grid.ofRows
private theorem box215_gram83_run0_eq : (box215_gram79_right.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a790759091839083a95398538153a05380534351)) = box215_gram83_run0 := by decide +kernel

private def box215_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run0.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a7907590))).map Grid.toRows)
private def box215_gram83_run8 : Option (Grid 12) := box215_gram83_run8Rows.map Grid.ofRows
private theorem box215_gram83_run8_eq : (box215_gram83_run0.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a7907590)) = box215_gram83_run8 := by decide +kernel

private def box215_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run8.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a4))).map Grid.toRows)
private def box215_gram83_run16 : Option (Grid 12) := box215_gram83_run16Rows.map Grid.ofRows
private theorem box215_gram83_run16_eq : (box215_gram83_run8.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a4)) = box215_gram83_run16 := by decide +kernel

private def box215_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run16.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a4))).map Grid.toRows)
private def box215_gram83_run24 : Option (Grid 12) := box215_gram83_run24Rows.map Grid.ofRows
private theorem box215_gram83_run24_eq : (box215_gram83_run16.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a4)) = box215_gram83_run24 := by decide +kernel

private def box215_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run24.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031))).map Grid.toRows)
private def box215_gram83_run32 : Option (Grid 12) := box215_gram83_run32Rows.map Grid.ofRows
private theorem box215_gram83_run32_eq : (box215_gram83_run24.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031)) = box215_gram83_run32 := by decide +kernel

private def box215_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run32.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a4))).map Grid.toRows)
private def box215_gram83_run40 : Option (Grid 12) := box215_gram83_run40Rows.map Grid.ofRows
private theorem box215_gram83_run40_eq : (box215_gram83_run32.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a4)) = box215_gram83_run40 := by decide +kernel

private def box215_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run40.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a4))).map Grid.toRows)
private def box215_gram83_run48 : Option (Grid 12) := box215_gram83_run48Rows.map Grid.ofRows
private theorem box215_gram83_run48_eq : (box215_gram83_run40.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a4)) = box215_gram83_run48 := by decide +kernel

private def box215_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run48.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a471549173805375437082))).map Grid.toRows)
private def box215_gram83_run56 : Option (Grid 12) := box215_gram83_run56Rows.map Grid.ofRows
private theorem box215_gram83_run56_eq : (box215_gram83_run48.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6819573a463a471549173805375437082)) = box215_gram83_run56 := by decide +kernel

private def box215_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run56.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6))).map Grid.toRows)
private def box215_gram83_run64 : Option (Grid 12) := box215_gram83_run64Rows.map Grid.ofRows
private theorem box215_gram83_run64_eq : (box215_gram83_run56.bind (run (encodedSigns sides) 8 0x43a673a4715475437082873175316431731043a6)) = box215_gram83_run64 := by decide +kernel

private def box215_gram83_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_run64.bind (run (encodedSigns sides) 2 0x43a673a4))).map Grid.toRows)
private def box215_gram83_run72 : Option (Grid 12) := box215_gram83_run72Rows.map Grid.ofRows
private theorem box215_gram83_run72_eq : (box215_gram83_run64.bind (run (encodedSigns sides) 2 0x43a673a4)) = box215_gram83_run72 := by decide +kernel

private theorem box215_gram83_run : box215_gram79_right.bind (run (encodedSigns sides) 74 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a790759091839083a95398538153a05380534351) = box215_gram83_run72 :=
  run_from_eq (encodedSigns sides) 8 66 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a790759091839083a95398538153a05380534351 box215_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 58 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a7907590 box215_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 50 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a4 box215_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 42 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a4 box215_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 34 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031 box215_gram83_run32_eq (run_from_eq (encodedSigns sides) 8 26 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a4 box215_gram83_run40_eq (run_from_eq (encodedSigns sides) 8 18 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a4 box215_gram83_run48_eq (run_from_eq (encodedSigns sides) 8 10 0x43a673a4715475437082873175316431731043a6819573a463a471549173805375437082 box215_gram83_run56_eq (run_from_eq (encodedSigns sides) 8 2 0x43a673a4715475437082873175316431731043a6 box215_gram83_run64_eq (box215_gram83_run72_eq)))))))))

private def box215_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram83_run72 0 0 1 3 (81097781354069) false).map Grid.toRows)
private def box215_gram83_left : Option (Grid 12) := box215_gram83_leftRows.map Grid.ofRows
private theorem box215_gram83_left_eq : splitChild? (encodedSigns sides) box215_gram83_run72 0 0 1 3 (81097781354069) false = box215_gram83_left := by decide +kernel

private def box215_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram83_run72 0 0 1 3 (81097781354069) true).map Grid.toRows)
private def box215_gram83_right : Option (Grid 12) := box215_gram83_rightRows.map Grid.ofRows
private theorem box215_gram83_right_eq : splitChild? (encodedSigns sides) box215_gram83_run72 0 0 1 3 (81097781354069) true = box215_gram83_right := by decide +kernel

private def box215_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_left.bind (run (encodedSigns sides) 8 0xa9b696a39683a953a643a5434351534164316310))).map Grid.toRows)
private def box215_gram84_run0 : Option (Grid 12) := box215_gram84_run0Rows.map Grid.ofRows
private theorem box215_gram84_run0_eq : (box215_gram83_left.bind (run (encodedSigns sides) 8 0xa9b696a39683a953a643a5434351534164316310)) = box215_gram84_run0 := by decide +kernel

private def box215_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram84_run0.bind (run (encodedSigns sides) 2 0xa9b696a3))).map Grid.toRows)
private def box215_gram84_run8 : Option (Grid 12) := box215_gram84_run8Rows.map Grid.ofRows
private theorem box215_gram84_run8_eq : (box215_gram84_run0.bind (run (encodedSigns sides) 2 0xa9b696a3)) = box215_gram84_run8 := by decide +kernel

private theorem box215_gram84_run : box215_gram83_left.bind (run (encodedSigns sides) 10 0xa9b696a39683a953a643a5434351534164316310) = box215_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0xa9b696a39683a953a643a5434351534164316310 box215_gram84_run0_eq (box215_gram84_run8_eq)

def box215_gram84 : Tree 12 := .close 10 0xa9b696a39683a953a643a5434351534164316310
private theorem box215_gram84_checked : box215_gram84.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram83_left = true :=
  Tree.checkToFrom_close_eq box215_gram84_run (by decide +kernel)

private def box215_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram83_right.bind (run (encodedSigns sides) 3 0x734171307310))).map Grid.toRows)
private def box215_gram85_run0 : Option (Grid 12) := box215_gram85_run0Rows.map Grid.ofRows
private theorem box215_gram85_run0_eq : (box215_gram83_right.bind (run (encodedSigns sides) 3 0x734171307310)) = box215_gram85_run0 := by decide +kernel

private theorem box215_gram85_run : box215_gram83_right.bind (run (encodedSigns sides) 3 0x734171307310) = box215_gram85_run0 :=
  box215_gram85_run0_eq

def box215_gram85 : Tree 12 := .close 3 0x734171307310
private theorem box215_gram85_checked : box215_gram85.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram83_right = true :=
  Tree.checkToFrom_close_eq box215_gram85_run (by decide +kernel)

def box215_gram83 : Tree 12 := .split 74 0x43a673a4715475437082873175316431731043a6819573a463a4715491738053754370825041873164314031731043a673a463a47082873175316431731043a6819573a463a47154917380535041753164314031731043a673a463a47154643143a663a475316431731043a663a4643143a673a463a4643143a6915363816431a790759091839083a95398538153a05380534351 1 3 (81097781354069) box215_gram84 box215_gram85
private theorem box215_gram83_checked : box215_gram83.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram79_right = true :=
  Tree.checkToFrom_split_eq box215_gram83_run box215_gram83_left_eq box215_gram83_right_eq box215_gram84_checked box215_gram85_checked

def box215_gram79 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81735334629239) box215_gram80 box215_gram83
private theorem box215_gram79_checked : box215_gram79.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram78_left = true :=
  Tree.checkToFrom_split_eq box215_gram79_run box215_gram79_left_eq box215_gram79_right_eq box215_gram80_checked box215_gram83_checked

private def box215_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram78_right.bind (run (encodedSigns sides) 8 0x63816031a98581636381806165316031631060212130))).map Grid.toRows)
private def box215_gram86_run0 : Option (Grid 12) := box215_gram86_run0Rows.map Grid.ofRows
private theorem box215_gram86_run0_eq : (box215_gram78_right.bind (run (encodedSigns sides) 8 0x63816031a98581636381806165316031631060212130)) = box215_gram86_run0 := by decide +kernel

private def box215_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram86_run0.bind (run (encodedSigns sides) 3 0x63816031a985))).map Grid.toRows)
private def box215_gram86_run8 : Option (Grid 12) := box215_gram86_run8Rows.map Grid.ofRows
private theorem box215_gram86_run8_eq : (box215_gram86_run0.bind (run (encodedSigns sides) 3 0x63816031a985)) = box215_gram86_run8 := by decide +kernel

private theorem box215_gram86_run : box215_gram78_right.bind (run (encodedSigns sides) 11 0x63816031a98581636381806165316031631060212130) = box215_gram86_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x63816031a98581636381806165316031631060212130 box215_gram86_run0_eq (box215_gram86_run8_eq)

private def box215_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram86_run8 0 0 3 5 (-81735334629239) false).map Grid.toRows)
private def box215_gram86_left : Option (Grid 12) := box215_gram86_leftRows.map Grid.ofRows
private theorem box215_gram86_left_eq : splitChild? (encodedSigns sides) box215_gram86_run8 0 0 3 5 (-81735334629239) false = box215_gram86_left := by decide +kernel

private def box215_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram86_run8 0 0 3 5 (-81735334629239) true).map Grid.toRows)
private def box215_gram86_right : Option (Grid 12) := box215_gram86_rightRows.map Grid.ofRows
private theorem box215_gram86_right_eq : splitChild? (encodedSigns sides) box215_gram86_run8 0 0 3 5 (-81735334629239) true = box215_gram86_right := by decide +kernel

private def box215_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram86_left.bind (run (encodedSigns sides) 8 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box215_gram87_run0 : Option (Grid 12) := box215_gram87_run0Rows.map Grid.ofRows
private theorem box215_gram87_run0_eq : (box215_gram86_left.bind (run (encodedSigns sides) 8 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a8939083a9539853a1538053506143516531)) = box215_gram87_run0 := by decide +kernel

private def box215_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram87_run0.bind (run (encodedSigns sides) 8 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a893))).map Grid.toRows)
private def box215_gram87_run8 : Option (Grid 12) := box215_gram87_run8Rows.map Grid.ofRows
private theorem box215_gram87_run8_eq : (box215_gram87_run0.bind (run (encodedSigns sides) 8 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a893)) = box215_gram87_run8 := by decide +kernel

private def box215_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram87_run8.bind (run (encodedSigns sides) 8 0x73107154945075404097945040979450409773a440317590a750945043a6))).map Grid.toRows)
private def box215_gram87_run16 : Option (Grid 12) := box215_gram87_run16Rows.map Grid.ofRows
private theorem box215_gram87_run16_eq : (box215_gram87_run8.bind (run (encodedSigns sides) 8 0x73107154945075404097945040979450409773a440317590a750945043a6)) = box215_gram87_run16 := by decide +kernel

private def box215_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram87_run16.bind (run (encodedSigns sides) 7 0x7310715494507540409794504097))).map Grid.toRows)
private def box215_gram87_run24 : Option (Grid 12) := box215_gram87_run24Rows.map Grid.ofRows
private theorem box215_gram87_run24_eq : (box215_gram87_run16.bind (run (encodedSigns sides) 7 0x7310715494507540409794504097)) = box215_gram87_run24 := by decide +kernel

private theorem box215_gram87_run : box215_gram86_left.bind (run (encodedSigns sides) 31 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a8939083a9539853a1538053506143516531) = box215_gram87_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a8939083a9539853a1538053506143516531 box215_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 15 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a893 box215_gram87_run8_eq (run_from_eq (encodedSigns sides) 8 7 0x73107154945075404097945040979450409773a440317590a750945043a6 box215_gram87_run16_eq (box215_gram87_run24_eq)))

private def box215_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram87_run24 0 0 1 3 (102406633802081) false).map Grid.toRows)
private def box215_gram87_left : Option (Grid 12) := box215_gram87_leftRows.map Grid.ofRows
private theorem box215_gram87_left_eq : splitChild? (encodedSigns sides) box215_gram87_run24 0 0 1 3 (102406633802081) false = box215_gram87_left := by decide +kernel

private def box215_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram87_run24 0 0 1 3 (102406633802081) true).map Grid.toRows)
private def box215_gram87_right : Option (Grid 12) := box215_gram87_rightRows.map Grid.ofRows
private theorem box215_gram87_right_eq : splitChild? (encodedSigns sides) box215_gram87_run24 0 0 1 3 (102406633802081) true = box215_gram87_right := by decide +kernel

private def box215_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram87_left.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a496836583918381639153706250616451435186317631653140316310))).map Grid.toRows)
private def box215_gram88_run0 : Option (Grid 12) := box215_gram88_run0Rows.map Grid.ofRows
private theorem box215_gram88_run0_eq : (box215_gram87_left.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a496836583918381639153706250616451435186317631653140316310)) = box215_gram88_run0 := by decide +kernel

private def box215_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run0.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a4968365839183816391537062))).map Grid.toRows)
private def box215_gram88_run8 : Option (Grid 12) := box215_gram88_run8Rows.map Grid.ofRows
private theorem box215_gram88_run8_eq : (box215_gram88_run0.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a4968365839183816391537062)) = box215_gram88_run8 := by decide +kernel

private def box215_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run8.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6))).map Grid.toRows)
private def box215_gram88_run16 : Option (Grid 12) := box215_gram88_run16Rows.map Grid.ofRows
private theorem box215_gram88_run16_eq : (box215_gram88_run8.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6)) = box215_gram88_run16 := by decide +kernel

private def box215_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run16.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451))).map Grid.toRows)
private def box215_gram88_run24 : Option (Grid 12) := box215_gram88_run24Rows.map Grid.ofRows
private theorem box215_gram88_run24_eq : (box215_gram88_run16.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451)) = box215_gram88_run24 := by decide +kernel

private def box215_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run24.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a4))).map Grid.toRows)
private def box215_gram88_run32 : Option (Grid 12) := box215_gram88_run32Rows.map Grid.ofRows
private theorem box215_gram88_run32_eq : (box215_gram88_run24.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a4)) = box215_gram88_run32 := by decide +kernel

private def box215_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run32.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b8915061763140317590))).map Grid.toRows)
private def box215_gram88_run40 : Option (Grid 12) := box215_gram88_run40Rows.map Grid.ofRows
private theorem box215_gram88_run40_eq : (box215_gram88_run32.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b8915061763140317590)) = box215_gram88_run40 := by decide +kernel

private def box215_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run40.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154))).map Grid.toRows)
private def box215_gram88_run48 : Option (Grid 12) := box215_gram88_run48Rows.map Grid.ofRows
private theorem box215_gram88_run48_eq : (box215_gram88_run40.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154)) = box215_gram88_run48 := by decide +kernel

private def box215_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run48.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450))).map Grid.toRows)
private def box215_gram88_run56 : Option (Grid 12) := box215_gram88_run56Rows.map Grid.ofRows
private theorem box215_gram88_run56_eq : (box215_gram88_run48.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450)) = box215_gram88_run56 := by decide +kernel

private def box215_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run56.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3))).map Grid.toRows)
private def box215_gram88_run64 : Option (Grid 12) := box215_gram88_run64Rows.map Grid.ofRows
private theorem box215_gram88_run64_eq : (box215_gram88_run56.bind (run (encodedSigns sides) 8 0x975175419170713097ba73bab3a9a9b77094715497a3)) = box215_gram88_run64 := by decide +kernel

private def box215_gram88_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram88_run64.bind (run (encodedSigns sides) 3 0x975175419170))).map Grid.toRows)
private def box215_gram88_run72 : Option (Grid 12) := box215_gram88_run72Rows.map Grid.ofRows
private theorem box215_gram88_run72_eq : (box215_gram88_run64.bind (run (encodedSigns sides) 3 0x975175419170)) = box215_gram88_run72 := by decide +kernel

private theorem box215_gram88_run : box215_gram87_left.bind (run (encodedSigns sides) 75 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a496836583918381639153706250616451435186317631653140316310) = box215_gram88_run72 :=
  run_from_eq (encodedSigns sides) 8 67 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a496836583918381639153706250616451435186317631653140316310 box215_gram88_run0_eq (run_from_eq (encodedSigns sides) 8 59 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a4968365839183816391537062 box215_gram88_run8_eq (run_from_eq (encodedSigns sides) 8 51 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6 box215_gram88_run16_eq (run_from_eq (encodedSigns sides) 8 43 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451 box215_gram88_run24_eq (run_from_eq (encodedSigns sides) 8 35 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a4 box215_gram88_run32_eq (run_from_eq (encodedSigns sides) 8 27 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b8915061763140317590 box215_gram88_run40_eq (run_from_eq (encodedSigns sides) 8 19 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154 box215_gram88_run48_eq (run_from_eq (encodedSigns sides) 8 11 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450 box215_gram88_run56_eq (run_from_eq (encodedSigns sides) 8 3 0x975175419170713097ba73bab3a9a9b77094715497a3 box215_gram88_run64_eq (box215_gram88_run72_eq)))))))))

def box215_gram88 : Tree 12 := .close 75 0x975175419170713097ba73bab3a9a9b77094715497a3a793a9537062b3717631759097509450754073104097b18673a57094a5747154a79381637062b89150617631403175909750945075407310409743a6b18673a47154658391537062b891638150616451763140317590945075407310409743a6b19673a496836583918381639153706250616451435186317631653140316310
private theorem box215_gram88_checked : box215_gram88.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram87_left = true :=
  Tree.checkToFrom_close_eq box215_gram88_run (by decide +kernel)

private def box215_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram87_right.bind (run (encodedSigns sides) 8 0x60212130328621868163638186316310))).map Grid.toRows)
private def box215_gram89_run0 : Option (Grid 12) := box215_gram89_run0Rows.map Grid.ofRows
private theorem box215_gram89_run0_eq : (box215_gram87_right.bind (run (encodedSigns sides) 8 0x60212130328621868163638186316310)) = box215_gram89_run0 := by decide +kernel

private theorem box215_gram89_run : box215_gram87_right.bind (run (encodedSigns sides) 8 0x60212130328621868163638186316310) = box215_gram89_run0 :=
  box215_gram89_run0_eq

def box215_gram89 : Tree 12 := .close 8 0x60212130328621868163638186316310
private theorem box215_gram89_checked : box215_gram89.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram87_right = true :=
  Tree.checkToFrom_close_eq box215_gram89_run (by decide +kernel)

def box215_gram87 : Tree 12 := .split 31 0x73107154945075404097945040979450409773a440317590a750945043a6b89350616451a031403165a8b3a5a8939083a9539853a1538053506143516531 1 3 (102406633802081) box215_gram88 box215_gram89
private theorem box215_gram87_checked : box215_gram87.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram86_left = true :=
  Tree.checkToFrom_split_eq box215_gram87_run box215_gram87_left_eq box215_gram87_right_eq box215_gram88_checked box215_gram89_checked

private def box215_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583))).map Grid.toRows)
private def box215_gram90_run0 : Option (Grid 12) := box215_gram90_run0Rows.map Grid.ofRows
private theorem box215_gram90_run0_eq : (box215_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583)) = box215_gram90_run0 := by decide +kernel

private theorem box215_gram90_run : box215_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583) = box215_gram90_run0 :=
  box215_gram90_run0_eq

private def box215_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram90_run0 0 0 1 3 (102406633802081) false).map Grid.toRows)
private def box215_gram90_left : Option (Grid 12) := box215_gram90_leftRows.map Grid.ofRows
private theorem box215_gram90_left_eq : splitChild? (encodedSigns sides) box215_gram90_run0 0 0 1 3 (102406633802081) false = box215_gram90_left := by decide +kernel

private def box215_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram90_run0 0 0 1 3 (102406633802081) true).map Grid.toRows)
private def box215_gram90_right : Option (Grid 12) := box215_gram90_rightRows.map Grid.ofRows
private theorem box215_gram90_right_eq : splitChild? (encodedSigns sides) box215_gram90_run0 0 0 1 3 (102406633802081) true = box215_gram90_right := by decide +kernel

private def box215_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a47062763164317350754043a673a4645143516531503140316310))).map Grid.toRows)
private def box215_gram91_run0 : Option (Grid 12) := box215_gram91_run0Rows.map Grid.ofRows
private theorem box215_gram91_run0_eq : (box215_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a47062763164317350754043a673a4645143516531503140316310)) = box215_gram91_run0 := by decide +kernel

private def box215_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a470627631643173507540))).map Grid.toRows)
private def box215_gram91_run8 : Option (Grid 12) := box215_gram91_run8Rows.map Grid.ofRows
private theorem box215_gram91_run8_eq : (box215_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a470627631643173507540)) = box215_gram91_run8 := by decide +kernel

private def box215_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram91_run8.bind (run (encodedSigns sides) 2 0x73417130))).map Grid.toRows)
private def box215_gram91_run16 : Option (Grid 12) := box215_gram91_run16Rows.map Grid.ofRows
private theorem box215_gram91_run16_eq : (box215_gram91_run8.bind (run (encodedSigns sides) 2 0x73417130)) = box215_gram91_run16 := by decide +kernel

private theorem box215_gram91_run : box215_gram90_left.bind (run (encodedSigns sides) 18 0x73417130731043a673a47062763164317350754043a673a4645143516531503140316310) = box215_gram91_run16 :=
  run_from_eq (encodedSigns sides) 8 10 0x73417130731043a673a47062763164317350754043a673a4645143516531503140316310 box215_gram91_run0_eq (run_from_eq (encodedSigns sides) 8 2 0x73417130731043a673a470627631643173507540 box215_gram91_run8_eq (box215_gram91_run16_eq))

def box215_gram91 : Tree 12 := .close 18 0x73417130731043a673a47062763164317350754043a673a4645143516531503140316310
private theorem box215_gram91_checked : box215_gram91.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram90_left = true :=
  Tree.checkToFrom_close_eq box215_gram91_run (by decide +kernel)

private def box215_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram90_right.bind (run (encodedSigns sides) 8 0x60212130328621868163638186316310))).map Grid.toRows)
private def box215_gram92_run0 : Option (Grid 12) := box215_gram92_run0Rows.map Grid.ofRows
private theorem box215_gram92_run0_eq : (box215_gram90_right.bind (run (encodedSigns sides) 8 0x60212130328621868163638186316310)) = box215_gram92_run0 := by decide +kernel

private theorem box215_gram92_run : box215_gram90_right.bind (run (encodedSigns sides) 8 0x60212130328621868163638186316310) = box215_gram92_run0 :=
  box215_gram92_run0_eq

def box215_gram92 : Tree 12 := .close 8 0x60212130328621868163638186316310
private theorem box215_gram92_checked : box215_gram92.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram90_right = true :=
  Tree.checkToFrom_close_eq box215_gram92_run (by decide +kernel)

def box215_gram90 : Tree 12 := .split 6 0xa75043a6a053506164516583 1 3 (102406633802081) box215_gram91 box215_gram92
private theorem box215_gram90_checked : box215_gram90.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram86_right = true :=
  Tree.checkToFrom_split_eq box215_gram90_run box215_gram90_left_eq box215_gram90_right_eq box215_gram91_checked box215_gram92_checked

def box215_gram86 : Tree 12 := .split 11 0x63816031a98581636381806165316031631060212130 3 5 (-81735334629239) box215_gram87 box215_gram90
private theorem box215_gram86_checked : box215_gram86.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram78_right = true :=
  Tree.checkToFrom_split_eq box215_gram86_run box215_gram86_left_eq box215_gram86_right_eq box215_gram87_checked box215_gram90_checked

def box215_gram78 : Tree 12 := .split 1 0x9853 1 3 (91752207578075) box215_gram79 box215_gram86
theorem box215_gram78_checked : box215_gram78.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram68_right = true :=
  Tree.checkToFrom_split_eq box215_gram78_run box215_gram78_left_eq box215_gram78_right_eq box215_gram79_checked box215_gram86_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
