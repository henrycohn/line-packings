module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram145_right.bind (run row27658Orientation.signs 7 0xb08376539540b384435054715071))).map Grid.toRows)
private def box27658_9_gram155_run0 : Option (Grid 12) := box27658_9_gram155_run0Rows.map Grid.ofRows
private theorem box27658_9_gram155_run0_eq : (box27658_9_gram145_right.bind (run row27658Orientation.signs 7 0xb08376539540b384435054715071)) = box27658_9_gram155_run0 := by decide +kernel

private theorem box27658_9_gram155_run : box27658_9_gram145_right.bind (run row27658Orientation.signs 7 0xb08376539540b384435054715071) = box27658_9_gram155_run0 :=
  box27658_9_gram155_run0_eq

private def box27658_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram155_run0 0 0 0 7 (124633301410354) false).map Grid.toRows)
private def box27658_9_gram155_left : Option (Grid 12) := box27658_9_gram155_leftRows.map Grid.ofRows
private theorem box27658_9_gram155_left_eq : splitChild? row27658Orientation.signs box27658_9_gram155_run0 0 0 0 7 (124633301410354) false = box27658_9_gram155_left := by decide +kernel

private def box27658_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram155_run0 0 0 0 7 (124633301410354) true).map Grid.toRows)
private def box27658_9_gram155_right : Option (Grid 12) := box27658_9_gram155_rightRows.map Grid.ofRows
private theorem box27658_9_gram155_right_eq : splitChild? row27658Orientation.signs box27658_9_gram155_run0 0 0 0 7 (124633301410354) true = box27658_9_gram155_right := by decide +kernel

private theorem box27658_9_gram156_run : box27658_9_gram155_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram155_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram155_left

private def box27658_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram155_left 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27658_9_gram156_left : Option (Grid 12) := box27658_9_gram156_leftRows.map Grid.ofRows
private theorem box27658_9_gram156_left_eq : splitChild? row27658Orientation.signs box27658_9_gram155_left 0 0 1 7 (-74817066523812) false = box27658_9_gram156_left := by decide +kernel

private def box27658_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram155_left 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27658_9_gram156_right : Option (Grid 12) := box27658_9_gram156_rightRows.map Grid.ofRows
private theorem box27658_9_gram156_right_eq : splitChild? row27658Orientation.signs box27658_9_gram155_left 0 0 1 7 (-74817066523812) true = box27658_9_gram156_right := by decide +kernel

private def box27658_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram156_left.bind (run row27658Orientation.signs 18 0x9540b184b193917497409053425095409753905353414031b38484715471437150717310))).map Grid.toRows)
private def box27658_9_gram157_run0 : Option (Grid 12) := box27658_9_gram157_run0Rows.map Grid.ofRows
private theorem box27658_9_gram157_run0_eq : (box27658_9_gram156_left.bind (run row27658Orientation.signs 18 0x9540b184b193917497409053425095409753905353414031b38484715471437150717310)) = box27658_9_gram157_run0 := by decide +kernel

private theorem box27658_9_gram157_run : box27658_9_gram156_left.bind (run row27658Orientation.signs 18 0x9540b184b193917497409053425095409753905353414031b38484715471437150717310) = box27658_9_gram157_run0 :=
  box27658_9_gram157_run0_eq

private def box27658_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram157_run0 0 0 0 7 (119025238314279) false).map Grid.toRows)
private def box27658_9_gram157_left : Option (Grid 12) := box27658_9_gram157_leftRows.map Grid.ofRows
private theorem box27658_9_gram157_left_eq : splitChild? row27658Orientation.signs box27658_9_gram157_run0 0 0 0 7 (119025238314279) false = box27658_9_gram157_left := by decide +kernel

private def box27658_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram157_run0 0 0 0 7 (119025238314279) true).map Grid.toRows)
private def box27658_9_gram157_right : Option (Grid 12) := box27658_9_gram157_rightRows.map Grid.ofRows
private theorem box27658_9_gram157_right_eq : splitChild? row27658Orientation.signs box27658_9_gram157_run0 0 0 0 7 (119025238314279) true = box27658_9_gram157_right := by decide +kernel

private def box27658_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram157_left.bind (run row27658Orientation.signs 32 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197b296b2849174b6739253905365326132b781b2818271527142715341b29042702170b740974095402130b384b084507480739253905376324371407132707310))).map Grid.toRows)
private def box27658_9_gram158_run0 : Option (Grid 12) := box27658_9_gram158_run0Rows.map Grid.ofRows
private theorem box27658_9_gram158_run0_eq : (box27658_9_gram157_left.bind (run row27658Orientation.signs 32 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197b296b2849174b6739253905365326132b781b2818271527142715341b29042702170b740974095402130b384b084507480739253905376324371407132707310)) = box27658_9_gram158_run0 := by decide +kernel

private def box27658_9_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram158_run0.bind (run row27658Orientation.signs 32 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197))).map Grid.toRows)
private def box27658_9_gram158_run32 : Option (Grid 12) := box27658_9_gram158_run32Rows.map Grid.ofRows
private theorem box27658_9_gram158_run32_eq : (box27658_9_gram158_run0.bind (run row27658Orientation.signs 32 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197)) = box27658_9_gram158_run32 := by decide +kernel

private def box27658_9_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram158_run32.bind (run row27658Orientation.signs 21 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165))).map Grid.toRows)
private def box27658_9_gram158_run64 : Option (Grid 12) := box27658_9_gram158_run64Rows.map Grid.ofRows
private theorem box27658_9_gram158_run64_eq : (box27658_9_gram158_run32.bind (run row27658Orientation.signs 21 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165)) = box27658_9_gram158_run64 := by decide +kernel

private theorem box27658_9_gram158_run : box27658_9_gram157_left.bind (run row27658Orientation.signs 85 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197b296b2849174b6739253905365326132b781b2818271527142715341b29042702170b740974095402130b384b084507480739253905376324371407132707310) = box27658_9_gram158_run64 :=
  run_from_eq row27658Orientation.signs 32 53 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197b296b2849174b6739253905365326132b781b2818271527142715341b29042702170b740974095402130b384b084507480739253905376324371407132707310 box27658_9_gram158_run0_eq (run_from_eq row27658Orientation.signs 32 21 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197 box27658_9_gram158_run32_eq (box27658_9_gram158_run64_eq))

def box27658_9_gram158 : Tree 12 := .close 85 0xb182b1626152b13282b1b28165bab296b6a59265b593b193b1a2b621b32165bab5a6b296b6a5a265a165b593b1a26152b621b32165bab296a265a165b5936152b621b32165ba6197b2969174b593b6219270974095406197b296917492539053b6219270974095406197b296b2849174b6739253905365326132b781b2818271527142715341b29042702170b740974095402130b384b084507480739253905376324371407132707310
private theorem box27658_9_gram158_checked : box27658_9_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram158_run (by decide +kernel)

private def box27658_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram157_right.bind (run row27658Orientation.signs 12 0x954090539540534140318672763243718071507132707310))).map Grid.toRows)
private def box27658_9_gram159_run0 : Option (Grid 12) := box27658_9_gram159_run0Rows.map Grid.ofRows
private theorem box27658_9_gram159_run0_eq : (box27658_9_gram157_right.bind (run row27658Orientation.signs 12 0x954090539540534140318672763243718071507132707310)) = box27658_9_gram159_run0 := by decide +kernel

private theorem box27658_9_gram159_run : box27658_9_gram157_right.bind (run row27658Orientation.signs 12 0x954090539540534140318672763243718071507132707310) = box27658_9_gram159_run0 :=
  box27658_9_gram159_run0_eq

private def box27658_9_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram159_run0 0 0 1 7 (-77678158727251) false).map Grid.toRows)
private def box27658_9_gram159_left : Option (Grid 12) := box27658_9_gram159_leftRows.map Grid.ofRows
private theorem box27658_9_gram159_left_eq : splitChild? row27658Orientation.signs box27658_9_gram159_run0 0 0 1 7 (-77678158727251) false = box27658_9_gram159_left := by decide +kernel

private def box27658_9_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram159_run0 0 0 1 7 (-77678158727251) true).map Grid.toRows)
private def box27658_9_gram159_right : Option (Grid 12) := box27658_9_gram159_rightRows.map Grid.ofRows
private theorem box27658_9_gram159_right_eq : splitChild? row27658Orientation.signs box27658_9_gram159_run0 0 0 1 7 (-77678158727251) true = box27658_9_gram159_right := by decide +kernel

private def box27658_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram159_left.bind (run row27658Orientation.signs 32 0x81b6b176b6a5b69586756175b59376536132b781b7909740954065bab695b593b083905365328671534140319540b384527361739053763285715471437150714071327021707310))).map Grid.toRows)
private def box27658_9_gram160_run0 : Option (Grid 12) := box27658_9_gram160_run0Rows.map Grid.ofRows
private theorem box27658_9_gram160_run0_eq : (box27658_9_gram159_left.bind (run row27658Orientation.signs 32 0x81b6b176b6a5b69586756175b59376536132b781b7909740954065bab695b593b083905365328671534140319540b384527361739053763285715471437150714071327021707310)) = box27658_9_gram160_run0 := by decide +kernel

private def box27658_9_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram160_run0.bind (run row27658Orientation.signs 4 0x81b6b176b6a5b695))).map Grid.toRows)
private def box27658_9_gram160_run32 : Option (Grid 12) := box27658_9_gram160_run32Rows.map Grid.ofRows
private theorem box27658_9_gram160_run32_eq : (box27658_9_gram160_run0.bind (run row27658Orientation.signs 4 0x81b6b176b6a5b695)) = box27658_9_gram160_run32 := by decide +kernel

private theorem box27658_9_gram160_run : box27658_9_gram159_left.bind (run row27658Orientation.signs 36 0x81b6b176b6a5b69586756175b59376536132b781b7909740954065bab695b593b083905365328671534140319540b384527361739053763285715471437150714071327021707310) = box27658_9_gram160_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x81b6b176b6a5b69586756175b59376536132b781b7909740954065bab695b593b083905365328671534140319540b384527361739053763285715471437150714071327021707310 box27658_9_gram160_run0_eq (box27658_9_gram160_run32_eq)

def box27658_9_gram160 : Tree 12 := .close 36 0x81b6b176b6a5b69586756175b59376536132b781b7909740954065bab695b593b083905365328671534140319540b384527361739053763285715471437150714071327021707310
private theorem box27658_9_gram160_checked : box27658_9_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram159_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram160_run (by decide +kernel)

private def box27658_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram159_right.bind (run row27658Orientation.signs 32 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b59390536532613298719840954065ba619791742174b593b67352739053b781534150414270b74097409540b384b184b08450749053763284715471437150714071327021707310))).map Grid.toRows)
private def box27658_9_gram161_run0 : Option (Grid 12) := box27658_9_gram161_run0Rows.map Grid.ofRows
private theorem box27658_9_gram161_run0_eq : (box27658_9_gram159_right.bind (run row27658Orientation.signs 32 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b59390536532613298719840954065ba619791742174b593b67352739053b781534150414270b74097409540b384b184b08450749053763284715471437150714071327021707310)) = box27658_9_gram161_run0 := by decide +kernel

private def box27658_9_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram161_run0.bind (run row27658Orientation.signs 25 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b593905365326132))).map Grid.toRows)
private def box27658_9_gram161_run32 : Option (Grid 12) := box27658_9_gram161_run32Rows.map Grid.ofRows
private theorem box27658_9_gram161_run32_eq : (box27658_9_gram161_run0.bind (run row27658Orientation.signs 25 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b593905365326132)) = box27658_9_gram161_run32 := by decide +kernel

private theorem box27658_9_gram161_run : box27658_9_gram159_right.bind (run row27658Orientation.signs 57 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b59390536532613298719840954065ba619791742174b593b67352739053b781534150414270b74097409540b384b184b08450749053763284715471437150714071327021707310) = box27658_9_gram161_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b59390536532613298719840954065ba619791742174b593b67352739053b781534150414270b74097409540b384b184b08450749053763284715471437150714071327021707310 box27658_9_gram161_run0_eq (box27658_9_gram161_run32_eq)

def box27658_9_gram161 : Tree 12 := .close 57 0x10636153607253626352765165bab5a66175b684b593b683867164716451954065ba86b9b6a5b6956175b59390536532613298719840954065ba619791742174b593b67352739053b781534150414270b74097409540b384b184b08450749053763284715471437150714071327021707310
private theorem box27658_9_gram161_checked : box27658_9_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram159_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram161_run (by decide +kernel)

def box27658_9_gram159 : Tree 12 := .split 12 0x954090539540534140318672763243718071507132707310 1 7 (-77678158727251) box27658_9_gram160 box27658_9_gram161
private theorem box27658_9_gram159_checked : box27658_9_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram157_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram159_run box27658_9_gram159_left_eq box27658_9_gram159_right_eq box27658_9_gram160_checked box27658_9_gram161_checked

def box27658_9_gram157 : Tree 12 := .split 18 0x9540b184b193917497409053425095409753905353414031b38484715471437150717310 0 7 (119025238314279) box27658_9_gram158 box27658_9_gram159
private theorem box27658_9_gram157_checked : box27658_9_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram157_run box27658_9_gram157_left_eq box27658_9_gram157_right_eq box27658_9_gram158_checked box27658_9_gram159_checked

private def box27658_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram156_right.bind (run row27658Orientation.signs 28 0xb184b193917497409540b38421749053427043509540b0845074407153414031807397534253905386727632847154714371507132707310))).map Grid.toRows)
private def box27658_9_gram162_run0 : Option (Grid 12) := box27658_9_gram162_run0Rows.map Grid.ofRows
private theorem box27658_9_gram162_run0_eq : (box27658_9_gram156_right.bind (run row27658Orientation.signs 28 0xb184b193917497409540b38421749053427043509540b0845074407153414031807397534253905386727632847154714371507132707310)) = box27658_9_gram162_run0 := by decide +kernel

private theorem box27658_9_gram162_run : box27658_9_gram156_right.bind (run row27658Orientation.signs 28 0xb184b193917497409540b38421749053427043509540b0845074407153414031807397534253905386727632847154714371507132707310) = box27658_9_gram162_run0 :=
  box27658_9_gram162_run0_eq

private def box27658_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram162_run0 0 0 0 7 (119025238314279) false).map Grid.toRows)
private def box27658_9_gram162_left : Option (Grid 12) := box27658_9_gram162_leftRows.map Grid.ofRows
private theorem box27658_9_gram162_left_eq : splitChild? row27658Orientation.signs box27658_9_gram162_run0 0 0 0 7 (119025238314279) false = box27658_9_gram162_left := by decide +kernel

private def box27658_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram162_run0 0 0 0 7 (119025238314279) true).map Grid.toRows)
private def box27658_9_gram162_right : Option (Grid 12) := box27658_9_gram162_rightRows.map Grid.ofRows
private theorem box27658_9_gram162_right_eq : splitChild? row27658Orientation.signs box27658_9_gram162_run0 0 0 0 7 (119025238314279) true = box27658_9_gram162_right := by decide +kernel

private def box27658_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram162_left.bind (run row27658Orientation.signs 32 0x817484b2b48282b18271b296b284b1849253813284715341b621827042708130b296b284b184b28380739253b64364727632813261325371437182715271427140714270327021707310))).map Grid.toRows)
private def box27658_9_gram163_run0 : Option (Grid 12) := box27658_9_gram163_run0Rows.map Grid.ofRows
private theorem box27658_9_gram163_run0_eq : (box27658_9_gram162_left.bind (run row27658Orientation.signs 32 0x817484b2b48282b18271b296b284b1849253813284715341b621827042708130b296b284b184b28380739253b64364727632813261325371437182715271427140714270327021707310)) = box27658_9_gram163_run0 := by decide +kernel

private def box27658_9_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram163_run0.bind (run row27658Orientation.signs 5 0x817484b2b48282b18271))).map Grid.toRows)
private def box27658_9_gram163_run32 : Option (Grid 12) := box27658_9_gram163_run32Rows.map Grid.ofRows
private theorem box27658_9_gram163_run32_eq : (box27658_9_gram163_run0.bind (run row27658Orientation.signs 5 0x817484b2b48282b18271)) = box27658_9_gram163_run32 := by decide +kernel

private theorem box27658_9_gram163_run : box27658_9_gram162_left.bind (run row27658Orientation.signs 37 0x817484b2b48282b18271b296b284b1849253813284715341b621827042708130b296b284b184b28380739253b64364727632813261325371437182715271427140714270327021707310) = box27658_9_gram163_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x817484b2b48282b18271b296b284b1849253813284715341b621827042708130b296b284b184b28380739253b64364727632813261325371437182715271427140714270327021707310 box27658_9_gram163_run0_eq (box27658_9_gram163_run32_eq)

def box27658_9_gram163 : Tree 12 := .close 37 0x817484b2b48282b18271b296b284b1849253813284715341b621827042708130b296b284b184b28380739253b64364727632813261325371437182715271427140714270327021707310
private theorem box27658_9_gram163_checked : box27658_9_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram162_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram163_run (by decide +kernel)

private def box27658_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram162_right.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053863265326132b281827152714271534186218270427021709740954021306197b3845074807390537632b7814371807150714071b29092703270b74097407310))).map Grid.toRows)
private def box27658_9_gram164_run0 : Option (Grid 12) := box27658_9_gram164_run0Rows.map Grid.ofRows
private theorem box27658_9_gram164_run0_eq : (box27658_9_gram162_right.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053863265326132b281827152714271534186218270427021709740954021306197b3845074807390537632b7814371807150714071b29092703270b74097407310)) = box27658_9_gram164_run0 := by decide +kernel

private def box27658_9_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram164_run0.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053))).map Grid.toRows)
private def box27658_9_gram164_run32 : Option (Grid 12) := box27658_9_gram164_run32Rows.map Grid.ofRows
private theorem box27658_9_gram164_run32_eq : (box27658_9_gram164_run0.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053)) = box27658_9_gram164_run32 := by decide +kernel

private def box27658_9_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram164_run32.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b32198709270))).map Grid.toRows)
private def box27658_9_gram164_run64 : Option (Grid 12) := box27658_9_gram164_run64Rows.map Grid.ofRows
private theorem box27658_9_gram164_run64_eq : (box27658_9_gram164_run32.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b32198709270)) = box27658_9_gram164_run64 := by decide +kernel

private def box27658_9_gram164_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram164_run64.bind (run row27658Orientation.signs 4 0x81b6b186b176b6a5))).map Grid.toRows)
private def box27658_9_gram164_run96 : Option (Grid 12) := box27658_9_gram164_run96Rows.map Grid.ofRows
private theorem box27658_9_gram164_run96_eq : (box27658_9_gram164_run64.bind (run row27658Orientation.signs 4 0x81b6b186b176b6a5)) = box27658_9_gram164_run96 := by decide +kernel

private theorem box27658_9_gram164_run : box27658_9_gram162_right.bind (run row27658Orientation.signs 100 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053863265326132b281827152714271534186218270427021709740954021306197b3845074807390537632b7814371807150714071b29092703270b74097407310) = box27658_9_gram164_run96 :=
  run_from_eq row27658Orientation.signs 32 68 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053863265326132b281827152714271534186218270427021709740954021306197b3845074807390537632b7814371807150714071b29092703270b74097407310 box27658_9_gram164_run0_eq (run_from_eq row27658Orientation.signs 32 36 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053 box27658_9_gram164_run32_eq (run_from_eq row27658Orientation.signs 32 4 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b32198709270 box27658_9_gram164_run64_eq (box27658_9_gram164_run96_eq)))

def box27658_9_gram164 : Tree 12 := .close 100 0x81b6b186b176b6a56175b593b683b352b781862165ba86b9b5a6b296b6a561759265b684b593b1a26471b621b32165ba86b96497b296a265a165b593b193b6836152b321987092709840954065ba86b9b2969174b593b19392539053b621b3219870974095406197b296917492539053b62192709840974095406197b296b2849174b67392539053863265326132b281827152714271534186218270427021709740954021306197b3845074807390537632b7814371807150714071b29092703270b74097407310
private theorem box27658_9_gram164_checked : box27658_9_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram162_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram164_run (by decide +kernel)

def box27658_9_gram162 : Tree 12 := .split 28 0xb184b193917497409540b38421749053427043509540b0845074407153414031807397534253905386727632847154714371507132707310 0 7 (119025238314279) box27658_9_gram163 box27658_9_gram164
private theorem box27658_9_gram162_checked : box27658_9_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram156_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram162_run box27658_9_gram162_left_eq box27658_9_gram162_right_eq box27658_9_gram163_checked box27658_9_gram164_checked

def box27658_9_gram156 : Tree 12 := .split 0 0x0 1 7 (-74817066523812) box27658_9_gram157 box27658_9_gram162
private theorem box27658_9_gram156_checked : box27658_9_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram155_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram156_run box27658_9_gram156_left_eq box27658_9_gram156_right_eq box27658_9_gram157_checked box27658_9_gram162_checked

private def box27658_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram155_right.bind (run row27658Orientation.signs 27 0x95409053b1934031435095409140b3849174905353414031435097409540975390535341403195408672763243718071507132707310))).map Grid.toRows)
private def box27658_9_gram165_run0 : Option (Grid 12) := box27658_9_gram165_run0Rows.map Grid.ofRows
private theorem box27658_9_gram165_run0_eq : (box27658_9_gram155_right.bind (run row27658Orientation.signs 27 0x95409053b1934031435095409140b3849174905353414031435097409540975390535341403195408672763243718071507132707310)) = box27658_9_gram165_run0 := by decide +kernel

private theorem box27658_9_gram165_run : box27658_9_gram155_right.bind (run row27658Orientation.signs 27 0x95409053b1934031435095409140b3849174905353414031435097409540975390535341403195408672763243718071507132707310) = box27658_9_gram165_run0 :=
  box27658_9_gram165_run0_eq

private def box27658_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram165_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27658_9_gram165_left : Option (Grid 12) := box27658_9_gram165_leftRows.map Grid.ofRows
private theorem box27658_9_gram165_left_eq : splitChild? row27658Orientation.signs box27658_9_gram165_run0 0 0 1 7 (-74817066523812) false = box27658_9_gram165_left := by decide +kernel

private def box27658_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram165_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27658_9_gram165_right : Option (Grid 12) := box27658_9_gram165_rightRows.map Grid.ofRows
private theorem box27658_9_gram165_right_eq : splitChild? row27658Orientation.signs box27658_9_gram165_run0 0 0 1 7 (-74817066523812) true = box27658_9_gram165_right := by decide +kernel

private def box27658_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram165_left.bind (run row27658Orientation.signs 32 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065bab695917490536532b781b790b5909740954065bab695b084b593b083657352739053534140319540b384b1849053763284715471537143718071507132707310))).map Grid.toRows)
private def box27658_9_gram166_run0 : Option (Grid 12) := box27658_9_gram166_run0Rows.map Grid.ofRows
private theorem box27658_9_gram166_run0_eq : (box27658_9_gram165_left.bind (run row27658Orientation.signs 32 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065bab695917490536532b781b790b5909740954065bab695b084b593b083657352739053534140319540b384b1849053763284715471537143718071507132707310)) = box27658_9_gram166_run0 := by decide +kernel

private def box27658_9_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram166_run0.bind (run row27658Orientation.signs 25 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065ba))).map Grid.toRows)
private def box27658_9_gram166_run32 : Option (Grid 12) := box27658_9_gram166_run32Rows.map Grid.ofRows
private theorem box27658_9_gram166_run32_eq : (box27658_9_gram166_run0.bind (run row27658Orientation.signs 25 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065ba)) = box27658_9_gram166_run32 := by decide +kernel

private theorem box27658_9_gram166_run : box27658_9_gram165_left.bind (run row27658Orientation.signs 57 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065bab695917490536532b781b790b5909740954065bab695b084b593b083657352739053534140319540b384b1849053763284715471537143718071507132707310) = box27658_9_gram166_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065bab695917490536532b781b790b5909740954065bab695b084b593b083657352739053534140319540b384b1849053763284715471537143718071507132707310 box27658_9_gram166_run0_eq (box27658_9_gram166_run32_eq)

def box27658_9_gram166 : Tree 12 := .close 57 0x60756083806350636372607286b176b1b781b671867165ba86b9b5a6b176b6a5b6956175b19361737653b5909540914065bab695917490536532b781b790b5909740954065bab695b084b593b083657352739053534140319540b384b1849053763284715471537143718071507132707310
private theorem box27658_9_gram166_checked : box27658_9_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram165_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram166_run (by decide +kernel)

private def box27658_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram165_right.bind (run row27658Orientation.signs 9 0x534140319540b18490538471547143715071))).map Grid.toRows)
private def box27658_9_gram167_run0 : Option (Grid 12) := box27658_9_gram167_run0Rows.map Grid.ofRows
private theorem box27658_9_gram167_run0_eq : (box27658_9_gram165_right.bind (run row27658Orientation.signs 9 0x534140319540b18490538471547143715071)) = box27658_9_gram167_run0 := by decide +kernel

private theorem box27658_9_gram167_run : box27658_9_gram165_right.bind (run row27658Orientation.signs 9 0x534140319540b18490538471547143715071) = box27658_9_gram167_run0 :=
  box27658_9_gram167_run0_eq

private def box27658_9_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram167_run0 0 0 0 7 (130241364506429) false).map Grid.toRows)
private def box27658_9_gram167_left : Option (Grid 12) := box27658_9_gram167_leftRows.map Grid.ofRows
private theorem box27658_9_gram167_left_eq : splitChild? row27658Orientation.signs box27658_9_gram167_run0 0 0 0 7 (130241364506429) false = box27658_9_gram167_left := by decide +kernel

private def box27658_9_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram167_run0 0 0 0 7 (130241364506429) true).map Grid.toRows)
private def box27658_9_gram167_right : Option (Grid 12) := box27658_9_gram167_rightRows.map Grid.ofRows
private theorem box27658_9_gram167_right_eq : splitChild? row27658Orientation.signs box27658_9_gram167_run0 0 0 0 7 (130241364506429) true = box27658_9_gram167_right := by decide +kernel

private def box27658_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram167_left.bind (run row27658Orientation.signs 11 0xb790974090539540b083905353414031b38443717310))).map Grid.toRows)
private def box27658_9_gram168_run0 : Option (Grid 12) := box27658_9_gram168_run0Rows.map Grid.ofRows
private theorem box27658_9_gram168_run0_eq : (box27658_9_gram167_left.bind (run row27658Orientation.signs 11 0xb790974090539540b083905353414031b38443717310)) = box27658_9_gram168_run0 := by decide +kernel

private theorem box27658_9_gram168_run : box27658_9_gram167_left.bind (run row27658Orientation.signs 11 0xb790974090539540b083905353414031b38443717310) = box27658_9_gram168_run0 :=
  box27658_9_gram168_run0_eq

private def box27658_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram168_run0 0 0 1 7 (-71955974320373) false).map Grid.toRows)
private def box27658_9_gram168_left : Option (Grid 12) := box27658_9_gram168_leftRows.map Grid.ofRows
private theorem box27658_9_gram168_left_eq : splitChild? row27658Orientation.signs box27658_9_gram168_run0 0 0 1 7 (-71955974320373) false = box27658_9_gram168_left := by decide +kernel

private def box27658_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram168_run0 0 0 1 7 (-71955974320373) true).map Grid.toRows)
private def box27658_9_gram168_right : Option (Grid 12) := box27658_9_gram168_rightRows.map Grid.ofRows
private theorem box27658_9_gram168_right_eq : splitChild? row27658Orientation.signs box27658_9_gram168_run0 0 0 1 7 (-71955974320373) true = box27658_9_gram168_right := by decide +kernel

private def box27658_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram168_left.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175b593b19365329540914065bab6959174b5935273985390536532b78153414031b79097409540b384b18452736173905376328571847154714371507132707310))).map Grid.toRows)
private def box27658_9_gram169_run0 : Option (Grid 12) := box27658_9_gram169_run0Rows.map Grid.ofRows
private theorem box27658_9_gram169_run0_eq : (box27658_9_gram168_left.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175b593b19365329540914065bab6959174b5935273985390536532b78153414031b79097409540b384b18452736173905376328571847154714371507132707310)) = box27658_9_gram169_run0 := by decide +kernel

private def box27658_9_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram169_run0.bind (run row27658Orientation.signs 19 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175))).map Grid.toRows)
private def box27658_9_gram169_run32 : Option (Grid 12) := box27658_9_gram169_run32Rows.map Grid.ofRows
private theorem box27658_9_gram169_run32_eq : (box27658_9_gram169_run0.bind (run row27658Orientation.signs 19 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175)) = box27658_9_gram169_run32 := by decide +kernel

private theorem box27658_9_gram169_run : box27658_9_gram168_left.bind (run row27658Orientation.signs 51 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175b593b19365329540914065bab6959174b5935273985390536532b78153414031b79097409540b384b18452736173905376328571847154714371507132707310) = box27658_9_gram169_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175b593b19365329540914065bab6959174b5935273985390536532b78153414031b79097409540b384b18452736173905376328571847154714371507132707310 box27658_9_gram169_run0_eq (box27658_9_gram169_run32_eq)

def box27658_9_gram169 : Tree 12 := .close 51 0xb186b1768176b6a5617586b4b68386b1b6818671647165ba86b9b176b6a5b695987564756175b593b19365329540914065bab6959174b5935273985390536532b78153414031b79097409540b384b18452736173905376328571847154714371507132707310
private theorem box27658_9_gram169_checked : box27658_9_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram168_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram169_run (by decide +kernel)

private def box27658_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram168_right.bind (run row27658Orientation.signs 32 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba6197b695b593b193905398719740954091409174905365326132b7814071534140319540b384b184617321739053763285718471547143715071327021707310))).map Grid.toRows)
private def box27658_9_gram170_run0 : Option (Grid 12) := box27658_9_gram170_run0Rows.map Grid.ofRows
private theorem box27658_9_gram170_run0_eq : (box27658_9_gram168_right.bind (run row27658Orientation.signs 32 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba6197b695b593b193905398719740954091409174905365326132b7814071534140319540b384b184617321739053763285718471547143715071327021707310)) = box27658_9_gram170_run0 := by decide +kernel

private def box27658_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram170_run0.bind (run row27658Orientation.signs 15 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba))).map Grid.toRows)
private def box27658_9_gram170_run32 : Option (Grid 12) := box27658_9_gram170_run32Rows.map Grid.ofRows
private theorem box27658_9_gram170_run32_eq : (box27658_9_gram170_run0.bind (run row27658Orientation.signs 15 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba)) = box27658_9_gram170_run32 := by decide +kernel

private theorem box27658_9_gram170_run : box27658_9_gram168_right.bind (run row27658Orientation.signs 47 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba6197b695b593b193905398719740954091409174905365326132b7814071534140319540b384b184617321739053763285718471547143715071327021707310) = box27658_9_gram170_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba6197b695b593b193905398719740954091409174905365326132b7814071534140319540b384b184617321739053763285718471547143715071327021707310 box27658_9_gram170_run0_eq (box27658_9_gram170_run32_eq)

def box27658_9_gram170 : Tree 12 := .close 47 0x21755263635265bab684b593b67186716471954086b9b6a59875617565ba6197b695b593b193905398719740954091409174905365326132b7814071534140319540b384b184617321739053763285718471547143715071327021707310
private theorem box27658_9_gram170_checked : box27658_9_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram168_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram170_run (by decide +kernel)

def box27658_9_gram168 : Tree 12 := .split 11 0xb790974090539540b083905353414031b38443717310 1 7 (-71955974320373) box27658_9_gram169 box27658_9_gram170
private theorem box27658_9_gram168_checked : box27658_9_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram167_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram168_run box27658_9_gram168_left_eq box27658_9_gram168_right_eq box27658_9_gram169_checked box27658_9_gram170_checked

private def box27658_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram167_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284526363526532b590b4904270954065bab695b593b083527390536532b28153414031b29082709540b384b08452739253905343718271807150714231327021707310))).map Grid.toRows)
private def box27658_9_gram171_run0 : Option (Grid 12) := box27658_9_gram171_run0Rows.map Grid.ofRows
private theorem box27658_9_gram171_run0_eq : (box27658_9_gram167_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284526363526532b590b4904270954065bab695b593b083527390536532b28153414031b29082709540b384b08452739253905343718271807150714231327021707310)) = box27658_9_gram171_run0 := by decide +kernel

private def box27658_9_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram171_run0.bind (run row27658Orientation.signs 4 0xb2a5a265b2845263))).map Grid.toRows)
private def box27658_9_gram171_run32 : Option (Grid 12) := box27658_9_gram171_run32Rows.map Grid.ofRows
private theorem box27658_9_gram171_run32_eq : (box27658_9_gram171_run0.bind (run row27658Orientation.signs 4 0xb2a5a265b2845263)) = box27658_9_gram171_run32 := by decide +kernel

private theorem box27658_9_gram171_run : box27658_9_gram167_right.bind (run row27658Orientation.signs 36 0xb2a5a265b284526363526532b590b4904270954065bab695b593b083527390536532b28153414031b29082709540b384b08452739253905343718271807150714231327021707310) = box27658_9_gram171_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xb2a5a265b284526363526532b590b4904270954065bab695b593b083527390536532b28153414031b29082709540b384b08452739253905343718271807150714231327021707310 box27658_9_gram171_run0_eq (box27658_9_gram171_run32_eq)

def box27658_9_gram171 : Tree 12 := .close 36 0xb2a5a265b284526363526532b590b4904270954065bab695b593b083527390536532b28153414031b29082709540b384b08452739253905343718271807150714231327021707310
private theorem box27658_9_gram171_checked : box27658_9_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram167_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram171_run (by decide +kernel)

def box27658_9_gram167 : Tree 12 := .split 9 0x534140319540b18490538471547143715071 0 7 (130241364506429) box27658_9_gram168 box27658_9_gram171
private theorem box27658_9_gram167_checked : box27658_9_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram165_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram167_run box27658_9_gram167_left_eq box27658_9_gram167_right_eq box27658_9_gram168_checked box27658_9_gram171_checked

def box27658_9_gram165 : Tree 12 := .split 27 0x95409053b1934031435095409140b3849174905353414031435097409540975390535341403195408672763243718071507132707310 1 7 (-74817066523812) box27658_9_gram166 box27658_9_gram167
private theorem box27658_9_gram165_checked : box27658_9_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram155_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram165_run box27658_9_gram165_left_eq box27658_9_gram165_right_eq box27658_9_gram166_checked box27658_9_gram167_checked

def box27658_9_gram155 : Tree 12 := .split 7 0xb08376539540b384435054715071 0 7 (124633301410354) box27658_9_gram156 box27658_9_gram165
theorem box27658_9_gram155_checked : box27658_9_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram145_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram155_run box27658_9_gram155_left_eq box27658_9_gram155_right_eq box27658_9_gram156_checked box27658_9_gram165_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
