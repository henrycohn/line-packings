module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram56_left.bind (run row27658Orientation.signs 4 0xb384435054718071))).map Grid.toRows)
private def box27658_8_gram57_run0 : Option (Grid 12) := box27658_8_gram57_run0Rows.map Grid.ofRows
private theorem box27658_8_gram57_run0_eq : (box27658_8_gram56_left.bind (run row27658Orientation.signs 4 0xb384435054718071)) = box27658_8_gram57_run0 := by decide +kernel

private theorem box27658_8_gram57_run : box27658_8_gram56_left.bind (run row27658Orientation.signs 4 0xb384435054718071) = box27658_8_gram57_run0 :=
  box27658_8_gram57_run0_eq

private def box27658_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram57_run0 0 0 0 7 (79152518408003) false).map Grid.toRows)
private def box27658_8_gram57_left : Option (Grid 12) := box27658_8_gram57_leftRows.map Grid.ofRows
private theorem box27658_8_gram57_left_eq : splitChild? row27658Orientation.signs box27658_8_gram57_run0 0 0 0 7 (79152518408003) false = box27658_8_gram57_left := by decide +kernel

private def box27658_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram57_run0 0 0 0 7 (79152518408003) true).map Grid.toRows)
private def box27658_8_gram57_right : Option (Grid 12) := box27658_8_gram57_rightRows.map Grid.ofRows
private theorem box27658_8_gram57_right_eq : splitChild? row27658Orientation.signs box27658_8_gram57_run0 0 0 0 7 (79152518408003) true = box27658_8_gram57_right := by decide +kernel

private def box27658_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram57_left.bind (run row27658Orientation.signs 9 0x4051507121305074b0838073407132707310))).map Grid.toRows)
private def box27658_8_gram58_run0 : Option (Grid 12) := box27658_8_gram58_run0Rows.map Grid.ofRows
private theorem box27658_8_gram58_run0_eq : (box27658_8_gram57_left.bind (run row27658Orientation.signs 9 0x4051507121305074b0838073407132707310)) = box27658_8_gram58_run0 := by decide +kernel

private theorem box27658_8_gram58_run : box27658_8_gram57_left.bind (run row27658Orientation.signs 9 0x4051507121305074b0838073407132707310) = box27658_8_gram58_run0 :=
  box27658_8_gram58_run0_eq

private def box27658_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram58_run0 0 0 1 7 (-108894364977537) false).map Grid.toRows)
private def box27658_8_gram58_left : Option (Grid 12) := box27658_8_gram58_leftRows.map Grid.ofRows
private theorem box27658_8_gram58_left_eq : splitChild? row27658Orientation.signs box27658_8_gram58_run0 0 0 1 7 (-108894364977537) false = box27658_8_gram58_left := by decide +kernel

private def box27658_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram58_run0 0 0 1 7 (-108894364977537) true).map Grid.toRows)
private def box27658_8_gram58_right : Option (Grid 12) := box27658_8_gram58_rightRows.map Grid.ofRows
private theorem box27658_8_gram58_right_eq : splitChild? row27658Orientation.signs box27658_8_gram58_run0 0 0 1 7 (-108894364977537) true = box27658_8_gram58_right := by decide +kernel

private def box27658_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram58_left.bind (run row27658Orientation.signs 21 0xb184b19390539152b29092709740954091409053405153419540b384b084547152715071437021707310))).map Grid.toRows)
private def box27658_8_gram59_run0 : Option (Grid 12) := box27658_8_gram59_run0Rows.map Grid.ofRows
private theorem box27658_8_gram59_run0_eq : (box27658_8_gram58_left.bind (run row27658Orientation.signs 21 0xb184b19390539152b29092709740954091409053405153419540b384b084547152715071437021707310)) = box27658_8_gram59_run0 := by decide +kernel

private theorem box27658_8_gram59_run : box27658_8_gram58_left.bind (run row27658Orientation.signs 21 0xb184b19390539152b29092709740954091409053405153419540b384b084547152715071437021707310) = box27658_8_gram59_run0 :=
  box27658_8_gram59_run0_eq

private def box27658_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram59_run0 0 0 0 7 (73460370007012) false).map Grid.toRows)
private def box27658_8_gram59_left : Option (Grid 12) := box27658_8_gram59_leftRows.map Grid.ofRows
private theorem box27658_8_gram59_left_eq : splitChild? row27658Orientation.signs box27658_8_gram59_run0 0 0 0 7 (73460370007012) false = box27658_8_gram59_left := by decide +kernel

private def box27658_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram59_run0 0 0 0 7 (73460370007012) true).map Grid.toRows)
private def box27658_8_gram59_right : Option (Grid 12) := box27658_8_gram59_rightRows.map Grid.ofRows
private theorem box27658_8_gram59_right_eq : splitChild? row27658Orientation.signs box27658_8_gram59_run0 0 0 0 7 (73460370007012) true = box27658_8_gram59_right := by decide +kernel

private def box27658_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram59_left.bind (run row27658Orientation.signs 29 0x95639562635253414370954065bab584857385415341b6218470b284b5938273907380736132b281437182715271507140714251327021707310))).map Grid.toRows)
private def box27658_8_gram60_run0 : Option (Grid 12) := box27658_8_gram60_run0Rows.map Grid.ofRows
private theorem box27658_8_gram60_run0_eq : (box27658_8_gram59_left.bind (run row27658Orientation.signs 29 0x95639562635253414370954065bab584857385415341b6218470b284b5938273907380736132b281437182715271507140714251327021707310)) = box27658_8_gram60_run0 := by decide +kernel

private theorem box27658_8_gram60_run : box27658_8_gram59_left.bind (run row27658Orientation.signs 29 0x95639562635253414370954065bab584857385415341b6218470b284b5938273907380736132b281437182715271507140714251327021707310) = box27658_8_gram60_run0 :=
  box27658_8_gram60_run0_eq

def box27658_8_gram60 : Tree 12 := .close 29 0x95639562635253414370954065bab584857385415341b6218470b284b5938273907380736132b281437182715271507140714251327021707310
private theorem box27658_8_gram60_checked : box27658_8_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram60_run (by decide +kernel)

private def box27658_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram59_right.bind (run row27658Orientation.signs 32 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b59390739253653242515341b621847092708270a950974095406397b296b384907380739253a05276326132b2814371827152718071507192703270217097407310))).map Grid.toRows)
private def box27658_8_gram61_run0 : Option (Grid 12) := box27658_8_gram61_run0Rows.map Grid.ofRows
private theorem box27658_8_gram61_run0_eq : (box27658_8_gram59_right.bind (run row27658Orientation.signs 32 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b59390739253653242515341b621847092708270a950974095406397b296b384907380739253a05276326132b2814371827152718071507192703270217097407310)) = box27658_8_gram61_run0 := by decide +kernel

private def box27658_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram61_run0.bind (run row27658Orientation.signs 19 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b593))).map Grid.toRows)
private def box27658_8_gram61_run32 : Option (Grid 12) := box27658_8_gram61_run32Rows.map Grid.ofRows
private theorem box27658_8_gram61_run32_eq : (box27658_8_gram61_run0.bind (run row27658Orientation.signs 19 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b593)) = box27658_8_gram61_run32 := by decide +kernel

private theorem box27658_8_gram61_run : box27658_8_gram59_right.bind (run row27658Orientation.signs 51 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b59390739253653242515341b621847092708270a950974095406397b296b384907380739253a05276326132b2814371827152718071507192703270217097407310) = box27658_8_gram61_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b59390739253653242515341b621847092708270a950974095406397b296b384907380739253a05276326132b2814371827152718071507192703270217097407310 box27658_8_gram61_run0_eq (box27658_8_gram61_run32_eq)

def box27658_8_gram61 : Tree 12 := .close 51 0x715252bab5a6a296b6a5b593a952b352b62192709740954065bab296a296b6a5b284b184b59390739253653242515341b621847092708270a950974095406397b296b384907380739253a05276326132b2814371827152718071507192703270217097407310
private theorem box27658_8_gram61_checked : box27658_8_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram61_run (by decide +kernel)

def box27658_8_gram59 : Tree 12 := .split 21 0xb184b19390539152b29092709740954091409053405153419540b384b084547152715071437021707310 0 7 (73460370007012) box27658_8_gram60 box27658_8_gram61
private theorem box27658_8_gram59_checked : box27658_8_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram59_run box27658_8_gram59_left_eq box27658_8_gram59_right_eq box27658_8_gram60_checked box27658_8_gram61_checked

private def box27658_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram58_right.bind (run row27658Orientation.signs 32 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b1529152763265326132b281425140515341b2909870847092708270b170917043509740b54095403210b0848073615284715471437182715271507140715021327021707310))).map Grid.toRows)
private def box27658_8_gram62_run0 : Option (Grid 12) := box27658_8_gram62_run0Rows.map Grid.ofRows
private theorem box27658_8_gram62_run0_eq : (box27658_8_gram58_right.bind (run row27658Orientation.signs 32 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b1529152763265326132b281425140515341b2909870847092708270b170917043509740b54095403210b0848073615284715471437182715271507140715021327021707310)) = box27658_8_gram62_run0 := by decide +kernel

private def box27658_8_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram62_run0.bind (run row27658Orientation.signs 32 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b15291527632))).map Grid.toRows)
private def box27658_8_gram62_run32 : Option (Grid 12) := box27658_8_gram62_run32Rows.map Grid.ofRows
private theorem box27658_8_gram62_run32_eq : (box27658_8_gram62_run0.bind (run row27658Orientation.signs 32 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b15291527632)) = box27658_8_gram62_run32 := by decide +kernel

private def box27658_8_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram62_run32.bind (run row27658Orientation.signs 4 0x9563956263529540))).map Grid.toRows)
private def box27658_8_gram62_run64 : Option (Grid 12) := box27658_8_gram62_run64Rows.map Grid.ofRows
private theorem box27658_8_gram62_run64_eq : (box27658_8_gram62_run32.bind (run row27658Orientation.signs 4 0x9563956263529540)) = box27658_8_gram62_run64 := by decide +kernel

private theorem box27658_8_gram62_run : box27658_8_gram58_right.bind (run row27658Orientation.signs 68 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b1529152763265326132b281425140515341b2909870847092708270b170917043509740b54095403210b0848073615284715471437182715271507140715021327021707310) = box27658_8_gram62_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b1529152763265326132b281425140515341b2909870847092708270b170917043509740b54095403210b0848073615284715471437182715271507140715021327021707310 box27658_8_gram62_run0_eq (run_from_eq row27658Orientation.signs 32 4 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b15291527632 box27658_8_gram62_run32_eq (box27658_8_gram62_run64_eq))

def box27658_8_gram62 : Tree 12 := .close 68 0x956395626352954065ba63959053b6216150954065ba6097b2966094b284b1848193b62198708470427098409740b54091406497b296b284b184b084819392539053b1529152763265326132b281425140515341b2909870847092708270b170917043509740b54095403210b0848073615284715471437182715271507140715021327021707310
private theorem box27658_8_gram62_checked : box27658_8_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram62_run (by decide +kernel)

def box27658_8_gram58 : Tree 12 := .split 9 0x4051507121305074b0838073407132707310 1 7 (-108894364977537) box27658_8_gram59 box27658_8_gram62
private theorem box27658_8_gram58_checked : box27658_8_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram58_run box27658_8_gram58_left_eq box27658_8_gram58_right_eq box27658_8_gram59_checked box27658_8_gram62_checked

private def box27658_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram57_right.bind (run row27658Orientation.signs 7 0xb083425343718071437032707310))).map Grid.toRows)
private def box27658_8_gram63_run0 : Option (Grid 12) := box27658_8_gram63_run0Rows.map Grid.ofRows
private theorem box27658_8_gram63_run0_eq : (box27658_8_gram57_right.bind (run row27658Orientation.signs 7 0xb083425343718071437032707310)) = box27658_8_gram63_run0 := by decide +kernel

private theorem box27658_8_gram63_run : box27658_8_gram57_right.bind (run row27658Orientation.signs 7 0xb083425343718071437032707310) = box27658_8_gram63_run0 :=
  box27658_8_gram63_run0_eq

private def box27658_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram63_run0 0 0 1 7 (-108894364977537) false).map Grid.toRows)
private def box27658_8_gram63_left : Option (Grid 12) := box27658_8_gram63_leftRows.map Grid.ofRows
private theorem box27658_8_gram63_left_eq : splitChild? row27658Orientation.signs box27658_8_gram63_run0 0 0 1 7 (-108894364977537) false = box27658_8_gram63_left := by decide +kernel

private def box27658_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram63_run0 0 0 1 7 (-108894364977537) true).map Grid.toRows)
private def box27658_8_gram63_right : Option (Grid 12) := box27658_8_gram63_rightRows.map Grid.ofRows
private theorem box27658_8_gram63_right_eq : splitChild? row27658Orientation.signs box27658_8_gram63_run0 0 0 1 7 (-108894364977537) true = box27658_8_gram63_right := by decide +kernel

private def box27658_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram63_left.bind (run row27658Orientation.signs 14 0x954065bab59390539540534150414031a175b3845471437150717310))).map Grid.toRows)
private def box27658_8_gram64_run0 : Option (Grid 12) := box27658_8_gram64_run0Rows.map Grid.ofRows
private theorem box27658_8_gram64_run0_eq : (box27658_8_gram63_left.bind (run row27658Orientation.signs 14 0x954065bab59390539540534150414031a175b3845471437150717310)) = box27658_8_gram64_run0 := by decide +kernel

private theorem box27658_8_gram64_run : box27658_8_gram63_left.bind (run row27658Orientation.signs 14 0x954065bab59390539540534150414031a175b3845471437150717310) = box27658_8_gram64_run0 :=
  box27658_8_gram64_run0_eq

private def box27658_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram64_run0 0 0 0 7 (84844666808994) false).map Grid.toRows)
private def box27658_8_gram64_left : Option (Grid 12) := box27658_8_gram64_leftRows.map Grid.ofRows
private theorem box27658_8_gram64_left_eq : splitChild? row27658Orientation.signs box27658_8_gram64_run0 0 0 0 7 (84844666808994) false = box27658_8_gram64_left := by decide +kernel

private def box27658_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram64_run0 0 0 0 7 (84844666808994) true).map Grid.toRows)
private def box27658_8_gram64_right : Option (Grid 12) := box27658_8_gram64_rightRows.map Grid.ofRows
private theorem box27658_8_gram64_right_eq : splitChild? row27658Orientation.signs box27658_8_gram64_run0 0 0 0 7 (84844666808994) true = box27658_8_gram64_right := by decide +kernel

private def box27658_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram64_left.bind (run row27658Orientation.signs 32 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b19391739053a152a0529270a95097409540a2969253905382715271a35140515341b29092702170a95095402130b0849174b0839053a052437150714071327097407310))).map Grid.toRows)
private def box27658_8_gram65_run0 : Option (Grid 12) := box27658_8_gram65_run0Rows.map Grid.ofRows
private theorem box27658_8_gram65_run0_eq : (box27658_8_gram64_left.bind (run row27658Orientation.signs 32 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b19391739053a152a0529270a95097409540a2969253905382715271a35140515341b29092702170a95095402130b0849174b0839053a052437150714071327097407310)) = box27658_8_gram65_run0 := by decide +kernel

private def box27658_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram65_run0.bind (run row27658Orientation.signs 24 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b1939173))).map Grid.toRows)
private def box27658_8_gram65_run32 : Option (Grid 12) := box27658_8_gram65_run32Rows.map Grid.ofRows
private theorem box27658_8_gram65_run32_eq : (box27658_8_gram65_run0.bind (run row27658Orientation.signs 24 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b1939173)) = box27658_8_gram65_run32 := by decide +kernel

private theorem box27658_8_gram65_run : box27658_8_gram64_left.bind (run row27658Orientation.signs 56 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b19391739053a152a0529270a95097409540a2969253905382715271a35140515341b29092702170a95095402130b0849174b0839053a052437150714071327097407310) = box27658_8_gram65_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b19391739053a152a0529270a95097409540a2969253905382715271a35140515341b29092702170a95095402130b0849174b0839053a052437150714071327097407310 box27658_8_gram65_run0_eq (box27658_8_gram65_run32_eq)

def box27658_8_gram65 : Tree 12 := .close 56 0x21b8b2a5b593a263b1a2b352a352b152a152a3b9a296b2a5b593a263a952a352b281a3219270a950a3b9a296b19391739053a152a0529270a95097409540a2969253905382715271a35140515341b29092702170a95095402130b0849174b0839053a052437150714071327097407310
private theorem box27658_8_gram65_checked : box27658_8_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram65_run (by decide +kernel)

private def box27658_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram64_right.bind (run row27658Orientation.signs 32 0x65a3a3526532a321a3b96397a9b6a296b6a5a165b59352739253763265326132534197409540213065ba6397a9b6b6a5b384b5936573527350739053763243715071534140314370327097407310))).map Grid.toRows)
private def box27658_8_gram66_run0 : Option (Grid 12) := box27658_8_gram66_run0Rows.map Grid.ofRows
private theorem box27658_8_gram66_run0_eq : (box27658_8_gram64_right.bind (run row27658Orientation.signs 32 0x65a3a3526532a321a3b96397a9b6a296b6a5a165b59352739253763265326132534197409540213065ba6397a9b6b6a5b384b5936573527350739053763243715071534140314370327097407310)) = box27658_8_gram66_run0 := by decide +kernel

private def box27658_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram66_run0.bind (run row27658Orientation.signs 7 0x65a3a3526532a321a3b96397a9b6))).map Grid.toRows)
private def box27658_8_gram66_run32 : Option (Grid 12) := box27658_8_gram66_run32Rows.map Grid.ofRows
private theorem box27658_8_gram66_run32_eq : (box27658_8_gram66_run0.bind (run row27658Orientation.signs 7 0x65a3a3526532a321a3b96397a9b6)) = box27658_8_gram66_run32 := by decide +kernel

private theorem box27658_8_gram66_run : box27658_8_gram64_right.bind (run row27658Orientation.signs 39 0x65a3a3526532a321a3b96397a9b6a296b6a5a165b59352739253763265326132534197409540213065ba6397a9b6b6a5b384b5936573527350739053763243715071534140314370327097407310) = box27658_8_gram66_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x65a3a3526532a321a3b96397a9b6a296b6a5a165b59352739253763265326132534197409540213065ba6397a9b6b6a5b384b5936573527350739053763243715071534140314370327097407310 box27658_8_gram66_run0_eq (box27658_8_gram66_run32_eq)

def box27658_8_gram66 : Tree 12 := .close 39 0x65a3a3526532a321a3b96397a9b6a296b6a5a165b59352739253763265326132534197409540213065ba6397a9b6b6a5b384b5936573527350739053763243715071534140314370327097407310
private theorem box27658_8_gram66_checked : box27658_8_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram66_run (by decide +kernel)

def box27658_8_gram64 : Tree 12 := .split 14 0x954065bab59390539540534150414031a175b3845471437150717310 0 7 (84844666808994) box27658_8_gram65 box27658_8_gram66
private theorem box27658_8_gram64_checked : box27658_8_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram64_run box27658_8_gram64_left_eq box27658_8_gram64_right_eq box27658_8_gram65_checked box27658_8_gram66_checked

private def box27658_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram63_right.bind (run row27658Orientation.signs 24 0x52712170b1842174b193905342709175b08491744051974095409053507153419540b384507484715471437150714071))).map Grid.toRows)
private def box27658_8_gram67_run0 : Option (Grid 12) := box27658_8_gram67_run0Rows.map Grid.ofRows
private theorem box27658_8_gram67_run0_eq : (box27658_8_gram63_right.bind (run row27658Orientation.signs 24 0x52712170b1842174b193905342709175b08491744051974095409053507153419540b384507484715471437150714071)) = box27658_8_gram67_run0 := by decide +kernel

private theorem box27658_8_gram67_run : box27658_8_gram63_right.bind (run row27658Orientation.signs 24 0x52712170b1842174b193905342709175b08491744051974095409053507153419540b384507484715471437150714071) = box27658_8_gram67_run0 :=
  box27658_8_gram67_run0_eq

private def box27658_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram67_run0 0 0 0 7 (84844666808994) false).map Grid.toRows)
private def box27658_8_gram67_left : Option (Grid 12) := box27658_8_gram67_leftRows.map Grid.ofRows
private theorem box27658_8_gram67_left_eq : splitChild? row27658Orientation.signs box27658_8_gram67_run0 0 0 0 7 (84844666808994) false = box27658_8_gram67_left := by decide +kernel

private def box27658_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram67_run0 0 0 0 7 (84844666808994) true).map Grid.toRows)
private def box27658_8_gram67_right : Option (Grid 12) := box27658_8_gram67_rightRows.map Grid.ofRows
private theorem box27658_8_gram67_right_eq : splitChild? row27658Orientation.signs box27658_8_gram67_run0 0 0 0 7 (84844666808994) true = box27658_8_gram67_right := by decide +kernel

private def box27658_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram67_left.bind (run row27658Orientation.signs 30 0x6593956395626352954065bab59390535341b6219540b296b384b284827392536132b2814371827152714271507140714251b2909270327021707310))).map Grid.toRows)
private def box27658_8_gram68_run0 : Option (Grid 12) := box27658_8_gram68_run0Rows.map Grid.ofRows
private theorem box27658_8_gram68_run0_eq : (box27658_8_gram67_left.bind (run row27658Orientation.signs 30 0x6593956395626352954065bab59390535341b6219540b296b384b284827392536132b2814371827152714271507140714251b2909270327021707310)) = box27658_8_gram68_run0 := by decide +kernel

private theorem box27658_8_gram68_run : box27658_8_gram67_left.bind (run row27658Orientation.signs 30 0x6593956395626352954065bab59390535341b6219540b296b384b284827392536132b2814371827152714271507140714251b2909270327021707310) = box27658_8_gram68_run0 :=
  box27658_8_gram68_run0_eq

def box27658_8_gram68 : Tree 12 := .close 30 0x6593956395626352954065bab59390535341b6219540b296b384b284827392536132b2814371827152714271507140714251b2909270327021707310
private theorem box27658_8_gram68_checked : box27658_8_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram68_run (by decide +kernel)

private def box27658_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram67_right.bind (run row27658Orientation.signs 32 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b59392539053653240515341b6219270a95097409540b296b6a5b384b59392539053a05265326132b28143718271527150715341b290437092703270217097407310))).map Grid.toRows)
private def box27658_8_gram69_run0 : Option (Grid 12) := box27658_8_gram69_run0Rows.map Grid.ofRows
private theorem box27658_8_gram69_run0_eq : (box27658_8_gram67_right.bind (run row27658Orientation.signs 32 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b59392539053653240515341b6219270a95097409540b296b6a5b384b59392539053a05265326132b28143718271527150715341b290437092703270217097407310)) = box27658_8_gram69_run0 := by decide +kernel

private def box27658_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram69_run0.bind (run row27658Orientation.signs 30 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b593))).map Grid.toRows)
private def box27658_8_gram69_run32 : Option (Grid 12) := box27658_8_gram69_run32Rows.map Grid.ofRows
private theorem box27658_8_gram69_run32_eq : (box27658_8_gram69_run0.bind (run row27658Orientation.signs 30 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b593)) = box27658_8_gram69_run32 := by decide +kernel

private theorem box27658_8_gram69_run : box27658_8_gram67_right.bind (run row27658Orientation.signs 62 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b59392539053653240515341b6219270a95097409540b296b6a5b384b59392539053a05265326132b28143718271527150715341b290437092703270217097407310) = box27658_8_gram69_run32 :=
  run_from_eq row27658Orientation.signs 32 30 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b59392539053653240515341b6219270a95097409540b296b6a5b384b59392539053a05265326132b28143718271527150715341b290437092703270217097407310 box27658_8_gram69_run0_eq (box27658_8_gram69_run32_eq)

def box27658_8_gram69 : Tree 12 := .close 62 0xb1a2b182a152b13282b1b281b261a296b6a5b593b1939173b352b1526152a950954065bab296b6a5a052b6219270974065bab296a296b6a59174b59392539053653240515341b6219270a95097409540b296b6a5b384b59392539053a05265326132b28143718271527150715341b290437092703270217097407310
private theorem box27658_8_gram69_checked : box27658_8_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram69_run (by decide +kernel)

def box27658_8_gram67 : Tree 12 := .split 24 0x52712170b1842174b193905342709175b08491744051974095409053507153419540b384507484715471437150714071 0 7 (84844666808994) box27658_8_gram68 box27658_8_gram69
private theorem box27658_8_gram67_checked : box27658_8_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram67_run box27658_8_gram67_left_eq box27658_8_gram67_right_eq box27658_8_gram68_checked box27658_8_gram69_checked

def box27658_8_gram63 : Tree 12 := .split 7 0xb083425343718071437032707310 1 7 (-108894364977537) box27658_8_gram64 box27658_8_gram67
private theorem box27658_8_gram63_checked : box27658_8_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram63_run box27658_8_gram63_left_eq box27658_8_gram63_right_eq box27658_8_gram64_checked box27658_8_gram67_checked

def box27658_8_gram57 : Tree 12 := .split 4 0xb384435054718071 0 7 (79152518408003) box27658_8_gram58 box27658_8_gram63
theorem box27658_8_gram57_checked : box27658_8_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram57_run box27658_8_gram57_left_eq box27658_8_gram57_right_eq box27658_8_gram58_checked box27658_8_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
