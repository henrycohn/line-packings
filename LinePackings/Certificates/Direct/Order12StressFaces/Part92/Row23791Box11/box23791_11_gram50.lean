module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

/-! # Gram checks for row 23791 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23791_11_gram50_run : box23791_11_gram36_right.bind (run row23791Orientation.signs 0 0x0) = box23791_11_gram36_right :=
  run_from_zero row23791Orientation.signs 0 box23791_11_gram36_right

private def box23791_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram36_right 0 0 1 2 (86181868693196) false).map Grid.toRows)
private def box23791_11_gram50_left : Option (Grid 12) := box23791_11_gram50_leftRows.map Grid.ofRows
private theorem box23791_11_gram50_left_eq : splitChild? row23791Orientation.signs box23791_11_gram36_right 0 0 1 2 (86181868693196) false = box23791_11_gram50_left := by decide +kernel

private def box23791_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram36_right 0 0 1 2 (86181868693196) true).map Grid.toRows)
private def box23791_11_gram50_right : Option (Grid 12) := box23791_11_gram50_rightRows.map Grid.ofRows
private theorem box23791_11_gram50_right_eq : splitChild? row23791Orientation.signs box23791_11_gram36_right 0 0 1 2 (86181868693196) true = box23791_11_gram50_right := by decide +kernel

private def box23791_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram50_left.bind (run row23791Orientation.signs 16 0x3210b287b1846152605281328421502121603210605250212160605250214210))).map Grid.toRows)
private def box23791_11_gram51_run0 : Option (Grid 12) := box23791_11_gram51_run0Rows.map Grid.ofRows
private theorem box23791_11_gram51_run0_eq : (box23791_11_gram50_left.bind (run row23791Orientation.signs 16 0x3210b287b1846152605281328421502121603210605250212160605250214210)) = box23791_11_gram51_run0 := by decide +kernel

private theorem box23791_11_gram51_run : box23791_11_gram50_left.bind (run row23791Orientation.signs 16 0x3210b287b1846152605281328421502121603210605250212160605250214210) = box23791_11_gram51_run0 :=
  box23791_11_gram51_run0_eq

private def box23791_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram51_run0 0 0 0 7 (187216822689445) false).map Grid.toRows)
private def box23791_11_gram51_left : Option (Grid 12) := box23791_11_gram51_leftRows.map Grid.ofRows
private theorem box23791_11_gram51_left_eq : splitChild? row23791Orientation.signs box23791_11_gram51_run0 0 0 0 7 (187216822689445) false = box23791_11_gram51_left := by decide +kernel

private def box23791_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram51_run0 0 0 0 7 (187216822689445) true).map Grid.toRows)
private def box23791_11_gram51_right : Option (Grid 12) := box23791_11_gram51_rightRows.map Grid.ofRows
private theorem box23791_11_gram51_right_eq : splitChild? row23791Orientation.signs box23791_11_gram51_run0 0 0 0 7 (187216822689445) true = box23791_11_gram51_right := by decide +kernel

private def box23791_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram51_left.bind (run row23791Orientation.signs 11 0x76217160813282617621716081326481826176217120))).map Grid.toRows)
private def box23791_11_gram52_run0 : Option (Grid 12) := box23791_11_gram52_run0Rows.map Grid.ofRows
private theorem box23791_11_gram52_run0_eq : (box23791_11_gram51_left.bind (run row23791Orientation.signs 11 0x76217160813282617621716081326481826176217120)) = box23791_11_gram52_run0 := by decide +kernel

private theorem box23791_11_gram52_run : box23791_11_gram51_left.bind (run row23791Orientation.signs 11 0x76217160813282617621716081326481826176217120) = box23791_11_gram52_run0 :=
  box23791_11_gram52_run0_eq

private def box23791_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram52_run0 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23791_11_gram52_left : Option (Grid 12) := box23791_11_gram52_leftRows.map Grid.ofRows
private theorem box23791_11_gram52_left_eq : splitChild? row23791Orientation.signs box23791_11_gram52_run0 0 0 1 2 (73133916978265) false = box23791_11_gram52_left := by decide +kernel

private def box23791_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram52_run0 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23791_11_gram52_right : Option (Grid 12) := box23791_11_gram52_rightRows.map Grid.ofRows
private theorem box23791_11_gram52_right_eq : splitChild? row23791Orientation.signs box23791_11_gram52_run0 0 0 1 2 (73133916978265) true = box23791_11_gram52_right := by decide +kernel

private def box23791_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram52_left.bind (run row23791Orientation.signs 32 0xb072b28182b7b287b087b18487b284b281324281b271876182618061762180217160216084b7b18487b2b182605284328132b271876174618261325176216421502171602160712061204210))).map Grid.toRows)
private def box23791_11_gram53_run0 : Option (Grid 12) := box23791_11_gram53_run0Rows.map Grid.ofRows
private theorem box23791_11_gram53_run0_eq : (box23791_11_gram52_left.bind (run row23791Orientation.signs 32 0xb072b28182b7b287b087b18487b284b281324281b271876182618061762180217160216084b7b18487b2b182605284328132b271876174618261325176216421502171602160712061204210)) = box23791_11_gram53_run0 := by decide +kernel

private def box23791_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram53_run0.bind (run row23791Orientation.signs 6 0xb072b28182b7b287b087b184))).map Grid.toRows)
private def box23791_11_gram53_run32 : Option (Grid 12) := box23791_11_gram53_run32Rows.map Grid.ofRows
private theorem box23791_11_gram53_run32_eq : (box23791_11_gram53_run0.bind (run row23791Orientation.signs 6 0xb072b28182b7b287b087b184)) = box23791_11_gram53_run32 := by decide +kernel

private theorem box23791_11_gram53_run : box23791_11_gram52_left.bind (run row23791Orientation.signs 38 0xb072b28182b7b287b087b18487b284b281324281b271876182618061762180217160216084b7b18487b2b182605284328132b271876174618261325176216421502171602160712061204210) = box23791_11_gram53_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0xb072b28182b7b287b087b18487b284b281324281b271876182618061762180217160216084b7b18487b2b182605284328132b271876174618261325176216421502171602160712061204210 box23791_11_gram53_run0_eq (box23791_11_gram53_run32_eq)

def box23791_11_gram53 : Tree 12 := .close 38 0xb072b28182b7b287b087b18487b284b281324281b271876182618061762180217160216084b7b18487b2b182605284328132b271876174618261325176216421502171602160712061204210
private theorem box23791_11_gram53_checked : box23791_11_gram53.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram53_run (by decide +kernel)

private def box23791_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram52_right.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481428192319186b1849283b27387b284b2b382b182916282619283b2739863b38281328261b273b38263526152605281324281b271826173215321502171203210))).map Grid.toRows)
private def box23791_11_gram54_run0 : Option (Grid 12) := box23791_11_gram54_run0Rows.map Grid.ofRows
private theorem box23791_11_gram54_run0_eq : (box23791_11_gram52_right.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481428192319186b1849283b27387b284b2b382b182916282619283b2739863b38281328261b273b38263526152605281324281b271826173215321502171203210)) = box23791_11_gram54_run0 := by decide +kernel

private def box23791_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram54_run0.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481))).map Grid.toRows)
private def box23791_11_gram54_run32 : Option (Grid 12) := box23791_11_gram54_run32Rows.map Grid.ofRows
private theorem box23791_11_gram54_run32_eq : (box23791_11_gram54_run0.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481)) = box23791_11_gram54_run32 := by decide +kernel

private def box23791_11_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram54_run32.bind (run row23791Orientation.signs 29 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761))).map Grid.toRows)
private def box23791_11_gram54_run64 : Option (Grid 12) := box23791_11_gram54_run64Rows.map Grid.ofRows
private theorem box23791_11_gram54_run64_eq : (box23791_11_gram54_run32.bind (run row23791Orientation.signs 29 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761)) = box23791_11_gram54_run64 := by decide +kernel

private theorem box23791_11_gram54_run : box23791_11_gram52_right.bind (run row23791Orientation.signs 93 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481428192319186b1849283b27387b284b2b382b182916282619283b2739863b38281328261b273b38263526152605281324281b271826173215321502171203210) = box23791_11_gram54_run64 :=
  run_from_eq row23791Orientation.signs 32 61 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481428192319186b1849283b27387b284b2b382b182916282619283b2739863b38281328261b273b38263526152605281324281b271826173215321502171203210 box23791_11_gram54_run0_eq (run_from_eq row23791Orientation.signs 32 29 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481 box23791_11_gram54_run32_eq (box23791_11_gram54_run64_eq))

def box23791_11_gram54 : Tree 12 := .close 93 0x724074a994a742a7a29697a4a674978387b27382648142817461406192316490946094a7918697a49783b27387b284b2b3827382648142818761746182614061903173219460716042b7b27387b284b2b3827382916281326481428182614061923190317621b27387b284b2b38273829162813264b1b6816481428192319186b1849283b27387b284b2b382b182916282619283b2739863b38281328261b273b38263526152605281324281b271826173215321502171203210
private theorem box23791_11_gram54_checked : box23791_11_gram54.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram54_run (by decide +kernel)

def box23791_11_gram52 : Tree 12 := .split 11 0x76217160813282617621716081326481826176217120 1 2 (73133916978265) box23791_11_gram53 box23791_11_gram54
private theorem box23791_11_gram52_checked : box23791_11_gram52.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram52_run box23791_11_gram52_left_eq box23791_11_gram52_right_eq box23791_11_gram53_checked box23791_11_gram54_checked

private def box23791_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram51_right.bind (run row23791Orientation.signs 6 0x617581327160826176217120))).map Grid.toRows)
private def box23791_11_gram55_run0 : Option (Grid 12) := box23791_11_gram55_run0Rows.map Grid.ofRows
private theorem box23791_11_gram55_run0_eq : (box23791_11_gram51_right.bind (run row23791Orientation.signs 6 0x617581327160826176217120)) = box23791_11_gram55_run0 := by decide +kernel

private theorem box23791_11_gram55_run : box23791_11_gram51_right.bind (run row23791Orientation.signs 6 0x617581327160826176217120) = box23791_11_gram55_run0 :=
  box23791_11_gram55_run0_eq

private def box23791_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram55_run0 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23791_11_gram55_left : Option (Grid 12) := box23791_11_gram55_leftRows.map Grid.ofRows
private theorem box23791_11_gram55_left_eq : splitChild? row23791Orientation.signs box23791_11_gram55_run0 0 0 1 2 (73133916978265) false = box23791_11_gram55_left := by decide +kernel

private def box23791_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram55_run0 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23791_11_gram55_right : Option (Grid 12) := box23791_11_gram55_rightRows.map Grid.ofRows
private theorem box23791_11_gram55_right_eq : splitChild? row23791Orientation.signs box23791_11_gram55_run0 0 0 1 2 (73133916978265) true = box23791_11_gram55_right := by decide +kernel

private def box23791_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram55_left.bind (run row23791Orientation.signs 10 0x32b7b283b382b372b27182613251732171206120))).map Grid.toRows)
private def box23791_11_gram56_run0 : Option (Grid 12) := box23791_11_gram56_run0Rows.map Grid.ofRows
private theorem box23791_11_gram56_run0_eq : (box23791_11_gram55_left.bind (run row23791Orientation.signs 10 0x32b7b283b382b372b27182613251732171206120)) = box23791_11_gram56_run0 := by decide +kernel

private theorem box23791_11_gram56_run : box23791_11_gram55_left.bind (run row23791Orientation.signs 10 0x32b7b283b382b372b27182613251732171206120) = box23791_11_gram56_run0 :=
  box23791_11_gram56_run0_eq

def box23791_11_gram56 : Tree 12 := .close 10 0x32b7b283b382b372b27182613251732171206120
private theorem box23791_11_gram56_checked : box23791_11_gram56.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram56_run (by decide +kernel)

private def box23791_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram55_right.bind (run row23791Orientation.signs 15 0x82b7872182b7813287618261762171606152605281328261762150213210))).map Grid.toRows)
private def box23791_11_gram57_run0 : Option (Grid 12) := box23791_11_gram57_run0Rows.map Grid.ofRows
private theorem box23791_11_gram57_run0_eq : (box23791_11_gram55_right.bind (run row23791Orientation.signs 15 0x82b7872182b7813287618261762171606152605281328261762150213210)) = box23791_11_gram57_run0 := by decide +kernel

private theorem box23791_11_gram57_run : box23791_11_gram55_right.bind (run row23791Orientation.signs 15 0x82b7872182b7813287618261762171606152605281328261762150213210) = box23791_11_gram57_run0 :=
  box23791_11_gram57_run0_eq

def box23791_11_gram57 : Tree 12 := .close 15 0x82b7872182b7813287618261762171606152605281328261762150213210
private theorem box23791_11_gram57_checked : box23791_11_gram57.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram57_run (by decide +kernel)

def box23791_11_gram55 : Tree 12 := .split 6 0x617581327160826176217120 1 2 (73133916978265) box23791_11_gram56 box23791_11_gram57
private theorem box23791_11_gram55_checked : box23791_11_gram55.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram55_run box23791_11_gram55_left_eq box23791_11_gram55_right_eq box23791_11_gram56_checked box23791_11_gram57_checked

def box23791_11_gram51 : Tree 12 := .split 16 0x3210b287b1846152605281328421502121603210605250212160605250214210 0 7 (187216822689445) box23791_11_gram52 box23791_11_gram55
private theorem box23791_11_gram51_checked : box23791_11_gram51.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram51_run box23791_11_gram51_left_eq box23791_11_gram51_right_eq box23791_11_gram52_checked box23791_11_gram55_checked

private def box23791_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram50_right.bind (run row23791Orientation.signs 32 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273b38221303210b273b38281328261732121307120321061528132826121303210b287853281328761826176212130712032106152813221303210213073203210))).map Grid.toRows)
private def box23791_11_gram58_run0 : Option (Grid 12) := box23791_11_gram58_run0Rows.map Grid.ofRows
private theorem box23791_11_gram58_run0_eq : (box23791_11_gram50_right.bind (run row23791Orientation.signs 32 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273b38221303210b273b38281328261732121307120321061528132826121303210b287853281328761826176212130712032106152813221303210213073203210)) = box23791_11_gram58_run0 := by decide +kernel

private def box23791_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram58_run0.bind (run row23791Orientation.signs 31 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273))).map Grid.toRows)
private def box23791_11_gram58_run32 : Option (Grid 12) := box23791_11_gram58_run32Rows.map Grid.ofRows
private theorem box23791_11_gram58_run32_eq : (box23791_11_gram58_run0.bind (run row23791Orientation.signs 31 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273)) = box23791_11_gram58_run32 := by decide +kernel

private theorem box23791_11_gram58_run : box23791_11_gram50_right.bind (run row23791Orientation.signs 63 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273b38221303210b273b38281328261732121307120321061528132826121303210b287853281328761826176212130712032106152813221303210213073203210) = box23791_11_gram58_run32 :=
  run_from_eq row23791Orientation.signs 32 31 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273b38221303210b273b38281328261732121307120321061528132826121303210b287853281328761826176212130712032106152813221303210213073203210 box23791_11_gram58_run0_eq (box23791_11_gram58_run32_eq)

private def box23791_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram58_run32 0 0 0 7 (187216822689445) false).map Grid.toRows)
private def box23791_11_gram58_left : Option (Grid 12) := box23791_11_gram58_leftRows.map Grid.ofRows
private theorem box23791_11_gram58_left_eq : splitChild? row23791Orientation.signs box23791_11_gram58_run32 0 0 0 7 (187216822689445) false = box23791_11_gram58_left := by decide +kernel

private def box23791_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram58_run32 0 0 0 7 (187216822689445) true).map Grid.toRows)
private def box23791_11_gram58_right : Option (Grid 12) := box23791_11_gram58_rightRows.map Grid.ofRows
private theorem box23791_11_gram58_right_eq : splitChild? row23791Orientation.signs box23791_11_gram58_run32 0 0 0 7 (187216822689445) true = box23791_11_gram58_right := by decide +kernel

private def box23791_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram58_left.bind (run row23791Orientation.signs 28 0x84b264814281406187b284b264814281b27384b2b382b273b3824281b27384b2b3824281b27384b2b3824281b273b382b271762173217120))).map Grid.toRows)
private def box23791_11_gram59_run0 : Option (Grid 12) := box23791_11_gram59_run0Rows.map Grid.ofRows
private theorem box23791_11_gram59_run0_eq : (box23791_11_gram58_left.bind (run row23791Orientation.signs 28 0x84b264814281406187b284b264814281b27384b2b382b273b3824281b27384b2b3824281b27384b2b3824281b273b382b271762173217120)) = box23791_11_gram59_run0 := by decide +kernel

private theorem box23791_11_gram59_run : box23791_11_gram58_left.bind (run row23791Orientation.signs 28 0x84b264814281406187b284b264814281b27384b2b382b273b3824281b27384b2b3824281b27384b2b3824281b273b382b271762173217120) = box23791_11_gram59_run0 :=
  box23791_11_gram59_run0_eq

private def box23791_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram59_run0 0 0 0 7 (176714677023314) false).map Grid.toRows)
private def box23791_11_gram59_left : Option (Grid 12) := box23791_11_gram59_leftRows.map Grid.ofRows
private theorem box23791_11_gram59_left_eq : splitChild? row23791Orientation.signs box23791_11_gram59_run0 0 0 0 7 (176714677023314) false = box23791_11_gram59_left := by decide +kernel

private def box23791_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram59_run0 0 0 0 7 (176714677023314) true).map Grid.toRows)
private def box23791_11_gram59_right : Option (Grid 12) := box23791_11_gram59_rightRows.map Grid.ofRows
private theorem box23791_11_gram59_right_eq : splitChild? row23791Orientation.signs box23791_11_gram59_run0 0 0 0 7 (176714677023314) true = box23791_11_gram59_right := by decide +kernel

private def box23791_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram59_left.bind (run row23791Orientation.signs 17 0x647264717641649074a994a797a49753753264814281537176217321946074607120))).map Grid.toRows)
private def box23791_11_gram60_run0 : Option (Grid 12) := box23791_11_gram60_run0Rows.map Grid.ofRows
private theorem box23791_11_gram60_run0_eq : (box23791_11_gram59_left.bind (run row23791Orientation.signs 17 0x647264717641649074a994a797a49753753264814281537176217321946074607120)) = box23791_11_gram60_run0 := by decide +kernel

private theorem box23791_11_gram60_run : box23791_11_gram59_left.bind (run row23791Orientation.signs 17 0x647264717641649074a994a797a49753753264814281537176217321946074607120) = box23791_11_gram60_run0 :=
  box23791_11_gram60_run0_eq

def box23791_11_gram60 : Tree 12 := .close 17 0x647264717641649074a994a797a49753753264814281537176217321946074607120
private theorem box23791_11_gram60_checked : box23791_11_gram60.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram60_run (by decide +kernel)

private def box23791_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram59_right.bind (run row23791Orientation.signs 32 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a797a4b273a24384b243b2b38273824382768174816481428194a797a4b27387b284b2b382976094607460b273b382a37276816481428187614061762173207120))).map Grid.toRows)
private def box23791_11_gram61_run0 : Option (Grid 12) := box23791_11_gram61_run0Rows.map Grid.ofRows
private theorem box23791_11_gram61_run0_eq : (box23791_11_gram59_right.bind (run row23791Orientation.signs 32 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a797a4b273a24384b243b2b38273824382768174816481428194a797a4b27387b284b2b382976094607460b273b382a37276816481428187614061762173207120)) = box23791_11_gram61_run0 := by decide +kernel

private def box23791_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram61_run0.bind (run row23791Orientation.signs 32 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a7))).map Grid.toRows)
private def box23791_11_gram61_run32 : Option (Grid 12) := box23791_11_gram61_run32Rows.map Grid.ofRows
private theorem box23791_11_gram61_run32_eq : (box23791_11_gram61_run0.bind (run row23791Orientation.signs 32 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a7)) = box23791_11_gram61_run32 := by decide +kernel

private def box23791_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram61_run32.bind (run row23791Orientation.signs 8 0x90a7a09797a490a4a094906497839083))).map Grid.toRows)
private def box23791_11_gram61_run64 : Option (Grid 12) := box23791_11_gram61_run64Rows.map Grid.ofRows
private theorem box23791_11_gram61_run64_eq : (box23791_11_gram61_run32.bind (run row23791Orientation.signs 8 0x90a7a09797a490a4a094906497839083)) = box23791_11_gram61_run64 := by decide +kernel

private theorem box23791_11_gram61_run : box23791_11_gram59_right.bind (run row23791Orientation.signs 72 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a797a4b273a24384b243b2b38273824382768174816481428194a797a4b27387b284b2b382976094607460b273b382a37276816481428187614061762173207120) = box23791_11_gram61_run64 :=
  run_from_eq row23791Orientation.signs 32 40 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a797a4b273a24384b243b2b38273824382768174816481428194a797a4b27387b284b2b382976094607460b273b382a37276816481428187614061762173207120 box23791_11_gram61_run0_eq (run_from_eq row23791Orientation.signs 32 8 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a7 box23791_11_gram61_run32_eq (box23791_11_gram61_run64_eq))

def box23791_11_gram61 : Tree 12 := .close 72 0x90a7a09797a490a4a0949064978390837382a07264817461406194a064909460984074a994a797a49863a24387b284b243b2b3824382a372a07263526481428153717461406164909760946094a742a797a4b273a24384b243b2b38273824382768174816481428194a797a4b27387b284b2b382976094607460b273b382a37276816481428187614061762173207120
private theorem box23791_11_gram61_checked : box23791_11_gram61.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram61_run (by decide +kernel)

def box23791_11_gram59 : Tree 12 := .split 28 0x84b264814281406187b284b264814281b27384b2b382b273b3824281b27384b2b3824281b27384b2b3824281b273b382b271762173217120 0 7 (176714677023314) box23791_11_gram60 box23791_11_gram61
private theorem box23791_11_gram59_checked : box23791_11_gram59.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram59_run box23791_11_gram59_left_eq box23791_11_gram59_right_eq box23791_11_gram60_checked box23791_11_gram61_checked

private def box23791_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram58_right.bind (run row23791Orientation.signs 32 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b3724281b27384b2b382b37242817160b27384b2b382b372428176217160b273b382b37284b1b273b382b182b372b273b382b37276217160b273b382762173207120))).map Grid.toRows)
private def box23791_11_gram62_run0 : Option (Grid 12) := box23791_11_gram62_run0Rows.map Grid.ofRows
private theorem box23791_11_gram62_run0_eq : (box23791_11_gram58_right.bind (run row23791Orientation.signs 32 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b3724281b27384b2b382b37242817160b27384b2b382b372428176217160b273b382b37284b1b273b382b182b372b273b382b37276217160b273b382762173207120)) = box23791_11_gram62_run0 := by decide +kernel

private def box23791_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram62_run0.bind (run row23791Orientation.signs 13 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b372))).map Grid.toRows)
private def box23791_11_gram62_run32 : Option (Grid 12) := box23791_11_gram62_run32Rows.map Grid.ofRows
private theorem box23791_11_gram62_run32_eq : (box23791_11_gram62_run0.bind (run row23791Orientation.signs 13 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b372)) = box23791_11_gram62_run32 := by decide +kernel

private theorem box23791_11_gram62_run : box23791_11_gram58_right.bind (run row23791Orientation.signs 45 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b3724281b27384b2b382b37242817160b27384b2b382b372428176217160b273b382b37284b1b273b382b182b372b273b382b37276217160b273b382762173207120) = box23791_11_gram62_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b3724281b27384b2b382b37242817160b27384b2b382b372428176217160b273b382b37284b1b273b382b182b372b273b382b37276217160b273b382762173207120 box23791_11_gram62_run0_eq (box23791_11_gram62_run32_eq)

private def box23791_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram62_run32 0 0 0 7 (197718968355576) false).map Grid.toRows)
private def box23791_11_gram62_left : Option (Grid 12) := box23791_11_gram62_leftRows.map Grid.ofRows
private theorem box23791_11_gram62_left_eq : splitChild? row23791Orientation.signs box23791_11_gram62_run32 0 0 0 7 (197718968355576) false = box23791_11_gram62_left := by decide +kernel

private def box23791_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram62_run32 0 0 0 7 (197718968355576) true).map Grid.toRows)
private def box23791_11_gram62_right : Option (Grid 12) := box23791_11_gram62_rightRows.map Grid.ofRows
private theorem box23791_11_gram62_right_eq : splitChild? row23791Orientation.signs box23791_11_gram62_run32 0 0 0 7 (197718968355576) true = box23791_11_gram62_right := by decide +kernel

private def box23791_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram62_left.bind (run row23791Orientation.signs 32 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b38273824382b372a372753264814281537176217160a276b27387b284b2b382b37275324281537176217160b27384b2b382b372753242815371b271762173217120))).map Grid.toRows)
private def box23791_11_gram63_run0 : Option (Grid 12) := box23791_11_gram63_run0Rows.map Grid.ofRows
private theorem box23791_11_gram63_run0_eq : (box23791_11_gram62_left.bind (run row23791Orientation.signs 32 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b38273824382b372a372753264814281537176217160a276b27387b284b2b382b37275324281537176217160b27384b2b382b372753242815371b271762173217120)) = box23791_11_gram63_run0 := by decide +kernel

private def box23791_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram63_run0.bind (run row23791Orientation.signs 32 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b382))).map Grid.toRows)
private def box23791_11_gram63_run32 : Option (Grid 12) := box23791_11_gram63_run32Rows.map Grid.ofRows
private theorem box23791_11_gram63_run32_eq : (box23791_11_gram63_run0.bind (run row23791Orientation.signs 32 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b382)) = box23791_11_gram63_run32 := by decide +kernel

private def box23791_11_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram63_run32.bind (run row23791Orientation.signs 32 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7))).map Grid.toRows)
private def box23791_11_gram63_run64 : Option (Grid 12) := box23791_11_gram63_run64Rows.map Grid.ofRows
private theorem box23791_11_gram63_run64_eq : (box23791_11_gram63_run32.bind (run row23791Orientation.signs 32 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7)) = box23791_11_gram63_run64 := by decide +kernel

private def box23791_11_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram63_run64.bind (run row23791Orientation.signs 22 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a841))).map Grid.toRows)
private def box23791_11_gram63_run96 : Option (Grid 12) := box23791_11_gram63_run96Rows.map Grid.ofRows
private theorem box23791_11_gram63_run96_eq : (box23791_11_gram63_run64.bind (run row23791Orientation.signs 22 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a841)) = box23791_11_gram63_run96 := by decide +kernel

private theorem box23791_11_gram63_run : box23791_11_gram62_left.bind (run row23791Orientation.signs 118 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b38273824382b372a372753264814281537176217160a276b27387b284b2b382b37275324281537176217160b27384b2b382b372753242815371b271762173217120) = box23791_11_gram63_run96 :=
  run_from_eq row23791Orientation.signs 32 86 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b38273824382b372a372753264814281537176217160a276b27387b284b2b382b37275324281537176217160b27384b2b382b372753242815371b271762173217120 box23791_11_gram63_run0_eq (run_from_eq row23791Orientation.signs 32 54 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b382 box23791_11_gram63_run32_eq (run_from_eq row23791Orientation.signs 32 22 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7 box23791_11_gram63_run64_eq (box23791_11_gram63_run96_eq)))

def box23791_11_gram63 : Tree 12 := .close 118 0x61a7a69771a697a5a584a184a893a693978387b284b2a582a3827382a37275327681a2814281a5715461a8419840a64094a742a7a896a096a1b497a49783b273a24387b284b243b2b3827382b372a172a072b132748164814281ba7187614061762194607160a640a0b742a7b087b184b2739863a24387b284b243b2b38273824382b372a372a172b072a0726352b13264814281537187617461406176217160b273a24387b284b243b2b38273824382b372a372753264814281537176217160a276b27387b284b2b382b37275324281537176217160b27384b2b382b372753242815371b271762173217120
private theorem box23791_11_gram63_checked : box23791_11_gram63.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram63_run (by decide +kernel)

private def box23791_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram62_right.bind (run row23791Orientation.signs 4 0x32b7b283b3727320))).map Grid.toRows)
private def box23791_11_gram64_run0 : Option (Grid 12) := box23791_11_gram64_run0Rows.map Grid.ofRows
private theorem box23791_11_gram64_run0_eq : (box23791_11_gram62_right.bind (run row23791Orientation.signs 4 0x32b7b283b3727320)) = box23791_11_gram64_run0 := by decide +kernel

private theorem box23791_11_gram64_run : box23791_11_gram62_right.bind (run row23791Orientation.signs 4 0x32b7b283b3727320) = box23791_11_gram64_run0 :=
  box23791_11_gram64_run0_eq

def box23791_11_gram64 : Tree 12 := .close 4 0x32b7b283b3727320
private theorem box23791_11_gram64_checked : box23791_11_gram64.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram64_run (by decide +kernel)

def box23791_11_gram62 : Tree 12 := .split 45 0xb18484b2b1324281b27384b2b382b3724281b27384b2b382b3724281b27384b2b382b37242817160b27384b2b382b372428176217160b273b382b37284b1b273b382b182b372b273b382b37276217160b273b382762173207120 0 7 (197718968355576) box23791_11_gram63 box23791_11_gram64
private theorem box23791_11_gram62_checked : box23791_11_gram62.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram62_run box23791_11_gram62_left_eq box23791_11_gram62_right_eq box23791_11_gram63_checked box23791_11_gram64_checked

def box23791_11_gram58 : Tree 12 := .split 63 0xb273b3824251b184b273b382548182618421b273b38285328132826180614251b273b382615260528132803254818561826173215021213071203210b273b38221303210b273b38281328261732121307120321061528132826121303210b287853281328761826176212130712032106152813221303210213073203210 0 7 (187216822689445) box23791_11_gram59 box23791_11_gram62
private theorem box23791_11_gram58_checked : box23791_11_gram58.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram58_run box23791_11_gram58_left_eq box23791_11_gram58_right_eq box23791_11_gram59_checked box23791_11_gram62_checked

def box23791_11_gram50 : Tree 12 := .split 0 0x0 1 2 (86181868693196) box23791_11_gram51 box23791_11_gram58
theorem box23791_11_gram50_checked : box23791_11_gram50.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram50_run box23791_11_gram50_left_eq box23791_11_gram50_right_eq box23791_11_gram51_checked box23791_11_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
