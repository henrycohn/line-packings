module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram274_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_11_gram275_run0 : Option (Grid 11) := box36647_11_gram275_run0Rows.map Grid.ofRows
private theorem box36647_11_gram275_run0_eq : (box36647_11_gram274_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_11_gram275_run0 := by decide +kernel

private theorem box36647_11_gram275_run : box36647_11_gram274_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_11_gram275_run0 :=
  box36647_11_gram275_run0_eq

private def box36647_11_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram275_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram275_left : Option (Grid 11) := box36647_11_gram275_leftRows.map Grid.ofRows
private theorem box36647_11_gram275_left_eq : splitChild? row36647Orientation.signs box36647_11_gram275_run0 0 0 4 5 (37184014893587) false = box36647_11_gram275_left := by decide +kernel

private def box36647_11_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram275_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram275_right : Option (Grid 11) := box36647_11_gram275_rightRows.map Grid.ofRows
private theorem box36647_11_gram275_right_eq : splitChild? row36647Orientation.signs box36647_11_gram275_run0 0 0 4 5 (37184014893587) true = box36647_11_gram275_right := by decide +kernel

private def box36647_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram275_left.bind (run row36647Orientation.signs 8 0x312021656152425121a6a46561949154))).map Grid.toRows)
private def box36647_11_gram276_run0 : Option (Grid 11) := box36647_11_gram276_run0Rows.map Grid.ofRows
private theorem box36647_11_gram276_run0_eq : (box36647_11_gram275_left.bind (run row36647Orientation.signs 8 0x312021656152425121a6a46561949154)) = box36647_11_gram276_run0 := by decide +kernel

private theorem box36647_11_gram276_run : box36647_11_gram275_left.bind (run row36647Orientation.signs 8 0x312021656152425121a6a46561949154) = box36647_11_gram276_run0 :=
  box36647_11_gram276_run0_eq

private def box36647_11_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram276_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram276_left : Option (Grid 11) := box36647_11_gram276_leftRows.map Grid.ofRows
private theorem box36647_11_gram276_left_eq : splitChild? row36647Orientation.signs box36647_11_gram276_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram276_left := by decide +kernel

private def box36647_11_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram276_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram276_right : Option (Grid 11) := box36647_11_gram276_rightRows.map Grid.ofRows
private theorem box36647_11_gram276_right_eq : splitChild? row36647Orientation.signs box36647_11_gram276_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram276_right := by decide +kernel

private def box36647_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram276_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a6819486549154215485a642a6a46586949564))).map Grid.toRows)
private def box36647_11_gram277_run0 : Option (Grid 11) := box36647_11_gram277_run0Rows.map Grid.ofRows
private theorem box36647_11_gram277_run0_eq : (box36647_11_gram276_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a6819486549154215485a642a6a46586949564)) = box36647_11_gram277_run0 := by decide +kernel

private def box36647_11_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram277_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a68194))).map Grid.toRows)
private def box36647_11_gram277_run8 : Option (Grid 11) := box36647_11_gram277_run8Rows.map Grid.ofRows
private theorem box36647_11_gram277_run8_eq : (box36647_11_gram277_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a68194)) = box36647_11_gram277_run8 := by decide +kernel

private def box36647_11_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram277_run8.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_11_gram277_run16 : Option (Grid 11) := box36647_11_gram277_run16Rows.map Grid.ofRows
private theorem box36647_11_gram277_run16_eq : (box36647_11_gram277_run8.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_11_gram277_run16 := by decide +kernel

private theorem box36647_11_gram277_run : box36647_11_gram276_left.bind (run row36647Orientation.signs 21 0x85a6865485a6865485a6865485a6865485a68654502185a6819486549154215485a642a6a46586949564) = box36647_11_gram277_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6865485a6865485a6865485a68654502185a6819486549154215485a642a6a46586949564 box36647_11_gram277_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a6865485a6865485a68654502185a68194 box36647_11_gram277_run8_eq (box36647_11_gram277_run16_eq))

private def box36647_11_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram277_run16 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram277_left : Option (Grid 11) := box36647_11_gram277_leftRows.map Grid.ofRows
private theorem box36647_11_gram277_left_eq : splitChild? row36647Orientation.signs box36647_11_gram277_run16 0 0 5 6 (112041907122222) false = box36647_11_gram277_left := by decide +kernel

private def box36647_11_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram277_run16 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram277_right : Option (Grid 11) := box36647_11_gram277_rightRows.map Grid.ofRows
private theorem box36647_11_gram277_right_eq : splitChild? row36647Orientation.signs box36647_11_gram277_run16 0 0 5 6 (112041907122222) true = box36647_11_gram277_right := by decide +kernel

private def box36647_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram277_left.bind (run row36647Orientation.signs 8 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a265426581652165956485648654615461526052))).map Grid.toRows)
private def box36647_11_gram278_run0 : Option (Grid 11) := box36647_11_gram278_run0Rows.map Grid.ofRows
private theorem box36647_11_gram278_run0_eq : (box36647_11_gram277_left.bind (run row36647Orientation.signs 8 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a265426581652165956485648654615461526052)) = box36647_11_gram278_run0 := by decide +kernel

private def box36647_11_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram278_run0.bind (run row36647Orientation.signs 8 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a2654265))).map Grid.toRows)
private def box36647_11_gram278_run8 : Option (Grid 11) := box36647_11_gram278_run8Rows.map Grid.ofRows
private theorem box36647_11_gram278_run8_eq : (box36647_11_gram278_run0.bind (run row36647Orientation.signs 8 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a2654265)) = box36647_11_gram278_run8 := by decide +kernel

private def box36647_11_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram278_run8.bind (run row36647Orientation.signs 8 0x8073704240818720812082107083874280418120821082a680658194865472549154))).map Grid.toRows)
private def box36647_11_gram278_run16 : Option (Grid 11) := box36647_11_gram278_run16Rows.map Grid.ofRows
private theorem box36647_11_gram278_run16_eq : (box36647_11_gram278_run8.bind (run row36647Orientation.signs 8 0x8073704240818720812082107083874280418120821082a680658194865472549154)) = box36647_11_gram278_run16 := by decide +kernel

private def box36647_11_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram278_run16.bind (run row36647Orientation.signs 8 0x807370424081872081208210708387428041))).map Grid.toRows)
private def box36647_11_gram278_run24 : Option (Grid 11) := box36647_11_gram278_run24Rows.map Grid.ofRows
private theorem box36647_11_gram278_run24_eq : (box36647_11_gram278_run16.bind (run row36647Orientation.signs 8 0x807370424081872081208210708387428041)) = box36647_11_gram278_run24 := by decide +kernel

private def box36647_11_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram278_run24.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_11_gram278_run32 : Option (Grid 11) := box36647_11_gram278_run32Rows.map Grid.ofRows
private theorem box36647_11_gram278_run32_eq : (box36647_11_gram278_run24.bind (run row36647Orientation.signs 1 0x8073)) = box36647_11_gram278_run32 := by decide +kernel

private theorem box36647_11_gram278_run : box36647_11_gram277_left.bind (run row36647Orientation.signs 33 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a265426581652165956485648654615461526052) = box36647_11_gram278_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a265426581652165956485648654615461526052 box36647_11_gram278_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a2654265 box36647_11_gram278_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x8073704240818720812082107083874280418120821082a680658194865472549154 box36647_11_gram278_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x807370424081872081208210708387428041 box36647_11_gram278_run24_eq (box36647_11_gram278_run32_eq))))

def box36647_11_gram278 : Tree 11 := .close 33 0x8073704240818720812082107083874280418120821082a680658194865472549154605250614051502185a67495a265426581652165956485648654615461526052
private theorem box36647_11_gram278_checked : box36647_11_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram277_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram278_run (by decide +kernel)

private def box36647_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram277_right.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6a465a265426521658654615461526052))).map Grid.toRows)
private def box36647_11_gram279_run0 : Option (Grid 11) := box36647_11_gram279_run0Rows.map Grid.ofRows
private theorem box36647_11_gram279_run0_eq : (box36647_11_gram277_right.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6a465a265426521658654615461526052)) = box36647_11_gram279_run0 := by decide +kernel

private def box36647_11_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram279_run0.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6))).map Grid.toRows)
private def box36647_11_gram279_run8 : Option (Grid 11) := box36647_11_gram279_run8Rows.map Grid.ofRows
private theorem box36647_11_gram279_run8_eq : (box36647_11_gram279_run0.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6)) = box36647_11_gram279_run8 := by decide +kernel

private def box36647_11_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram279_run8.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a6))).map Grid.toRows)
private def box36647_11_gram279_run16 : Option (Grid 11) := box36647_11_gram279_run16Rows.map Grid.ofRows
private theorem box36647_11_gram279_run16_eq : (box36647_11_gram279_run8.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a6)) = box36647_11_gram279_run16 := by decide +kernel

private def box36647_11_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram279_run16.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a6))).map Grid.toRows)
private def box36647_11_gram279_run24 : Option (Grid 11) := box36647_11_gram279_run24Rows.map Grid.ofRows
private theorem box36647_11_gram279_run24_eq : (box36647_11_gram279_run16.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a6)) = box36647_11_gram279_run24 := by decide +kernel

private def box36647_11_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram279_run24.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a084))).map Grid.toRows)
private def box36647_11_gram279_run32 : Option (Grid 11) := box36647_11_gram279_run32Rows.map Grid.ofRows
private theorem box36647_11_gram279_run32_eq : (box36647_11_gram279_run24.bind (run row36647Orientation.signs 8 0x20515041214040a84085a06580654065a084)) = box36647_11_gram279_run32 := by decide +kernel

private def box36647_11_gram279_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram279_run32.bind (run row36647Orientation.signs 1 0x2051))).map Grid.toRows)
private def box36647_11_gram279_run40 : Option (Grid 11) := box36647_11_gram279_run40Rows.map Grid.ofRows
private theorem box36647_11_gram279_run40_eq : (box36647_11_gram279_run32.bind (run row36647Orientation.signs 1 0x2051)) = box36647_11_gram279_run40 := by decide +kernel

private theorem box36647_11_gram279_run : box36647_11_gram277_right.bind (run row36647Orientation.signs 41 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6a465a265426521658654615461526052) = box36647_11_gram279_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6a465a265426521658654615461526052 box36647_11_gram279_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6 box36647_11_gram279_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a6 box36647_11_gram279_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a6 box36647_11_gram279_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x20515041214040a84085a06580654065a084 box36647_11_gram279_run32_eq (box36647_11_gram279_run40_eq)))))

def box36647_11_gram279 : Tree 11 := .close 41 0x20515041214040a84085a06580654065a08450846052504240818041812085a682a650848654408180418120821085a682a680658654605250614051502185a681a6a465a265426521658654615461526052
private theorem box36647_11_gram279_checked : box36647_11_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram277_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram279_run (by decide +kernel)

def box36647_11_gram277 : Tree 11 := .split 21 0x85a6865485a6865485a6865485a6865485a68654502185a6819486549154215485a642a6a46586949564 5 6 (112041907122222) box36647_11_gram278 box36647_11_gram279
private theorem box36647_11_gram277_checked : box36647_11_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram276_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram277_run box36647_11_gram277_left_eq box36647_11_gram277_right_eq box36647_11_gram278_checked box36647_11_gram279_checked

private def box36647_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram276_right.bind (run row36647Orientation.signs 8 0x85a68654605285a6865491544051502185a6216586a495646154))).map Grid.toRows)
private def box36647_11_gram280_run0 : Option (Grid 11) := box36647_11_gram280_run0Rows.map Grid.ofRows
private theorem box36647_11_gram280_run0_eq : (box36647_11_gram276_right.bind (run row36647Orientation.signs 8 0x85a68654605285a6865491544051502185a6216586a495646154)) = box36647_11_gram280_run0 := by decide +kernel

private def box36647_11_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram280_run0.bind (run row36647Orientation.signs 5 0x85a68654605285a68654))).map Grid.toRows)
private def box36647_11_gram280_run8 : Option (Grid 11) := box36647_11_gram280_run8Rows.map Grid.ofRows
private theorem box36647_11_gram280_run8_eq : (box36647_11_gram280_run0.bind (run row36647Orientation.signs 5 0x85a68654605285a68654)) = box36647_11_gram280_run8 := by decide +kernel

private theorem box36647_11_gram280_run : box36647_11_gram276_right.bind (run row36647Orientation.signs 13 0x85a68654605285a6865491544051502185a6216586a495646154) = box36647_11_gram280_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a68654605285a6865491544051502185a6216586a495646154 box36647_11_gram280_run0_eq (box36647_11_gram280_run8_eq)

private def box36647_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram280_run8 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram280_left : Option (Grid 11) := box36647_11_gram280_leftRows.map Grid.ofRows
private theorem box36647_11_gram280_left_eq : splitChild? row36647Orientation.signs box36647_11_gram280_run8 0 0 5 6 (112041907122222) false = box36647_11_gram280_left := by decide +kernel

private def box36647_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram280_run8 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram280_right : Option (Grid 11) := box36647_11_gram280_rightRows.map Grid.ofRows
private theorem box36647_11_gram280_right_eq : splitChild? row36647Orientation.signs box36647_11_gram280_run8 0 0 5 6 (112041907122222) true = box36647_11_gram280_right := by decide +kernel

private def box36647_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram280_left.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a16521658065819495648564916486546154615260525061))).map Grid.toRows)
private def box36647_11_gram281_run0 : Option (Grid 11) := box36647_11_gram281_run0Rows.map Grid.ofRows
private theorem box36647_11_gram281_run0_eq : (box36647_11_gram280_left.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a16521658065819495648564916486546154615260525061)) = box36647_11_gram281_run0 := by decide +kernel

private def box36647_11_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram281_run0.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a165216580658194))).map Grid.toRows)
private def box36647_11_gram281_run8 : Option (Grid 11) := box36647_11_gram281_run8Rows.map Grid.ofRows
private theorem box36647_11_gram281_run8_eq : (box36647_11_gram281_run0.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a165216580658194)) = box36647_11_gram281_run8 := by decide +kernel

private def box36647_11_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram281_run8.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a6))).map Grid.toRows)
private def box36647_11_gram281_run16 : Option (Grid 11) := box36647_11_gram281_run16Rows.map Grid.ofRows
private theorem box36647_11_gram281_run16_eq : (box36647_11_gram281_run8.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a6)) = box36647_11_gram281_run16 := by decide +kernel

private def box36647_11_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram281_run16.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a68065865472547083))).map Grid.toRows)
private def box36647_11_gram281_run24 : Option (Grid 11) := box36647_11_gram281_run24Rows.map Grid.ofRows
private theorem box36647_11_gram281_run24_eq : (box36647_11_gram281_run16.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270821043a885a682a68065865472547083)) = box36647_11_gram281_run24 := by decide +kernel

private def box36647_11_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram281_run24.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270))).map Grid.toRows)
private def box36647_11_gram281_run32 : Option (Grid 11) := box36647_11_gram281_run32Rows.map Grid.ofRows
private theorem box36647_11_gram281_run32_eq : (box36647_11_gram281_run24.bind (run row36647Orientation.signs 8 0x3210328431843274815482734382437287423270)) = box36647_11_gram281_run32 := by decide +kernel

private def box36647_11_gram281_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram281_run32.bind (run row36647Orientation.signs 2 0x32103284))).map Grid.toRows)
private def box36647_11_gram281_run40 : Option (Grid 11) := box36647_11_gram281_run40Rows.map Grid.ofRows
private theorem box36647_11_gram281_run40_eq : (box36647_11_gram281_run32.bind (run row36647Orientation.signs 2 0x32103284)) = box36647_11_gram281_run40 := by decide +kernel

private theorem box36647_11_gram281_run : box36647_11_gram280_left.bind (run row36647Orientation.signs 42 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a16521658065819495648564916486546154615260525061) = box36647_11_gram281_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a16521658065819495648564916486546154615260525061 box36647_11_gram281_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a165216580658194 box36647_11_gram281_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a6 box36647_11_gram281_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x3210328431843274815482734382437287423270821043a885a682a68065865472547083 box36647_11_gram281_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x3210328431843274815482734382437287423270 box36647_11_gram281_run32_eq (box36647_11_gram281_run40_eq)))))

def box36647_11_gram281 : Tree 11 := .close 42 0x3210328431843274815482734382437287423270821043a885a682a6806586547254708360528742506180415021821085a682a681a67495a2654265a16521658065819495648564916486546154615260525061
private theorem box36647_11_gram281_checked : box36647_11_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram280_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram281_run (by decide +kernel)

private def box36647_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram280_right.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265a1652165819495649164865461546152))).map Grid.toRows)
private def box36647_11_gram282_run0 : Option (Grid 11) := box36647_11_gram282_run0Rows.map Grid.ofRows
private theorem box36647_11_gram282_run0_eq : (box36647_11_gram280_right.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265a1652165819495649164865461546152)) = box36647_11_gram282_run0 := by decide +kernel

private def box36647_11_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram282_run0.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265))).map Grid.toRows)
private def box36647_11_gram282_run8 : Option (Grid 11) := box36647_11_gram282_run8Rows.map Grid.ofRows
private theorem box36647_11_gram282_run8_eq : (box36647_11_gram282_run0.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265)) = box36647_11_gram282_run8 := by decide +kernel

private def box36647_11_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram282_run8.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6806586547083a4526052874250618041))).map Grid.toRows)
private def box36647_11_gram282_run16 : Option (Grid 11) := box36647_11_gram282_run16Rows.map Grid.ofRows
private theorem box36647_11_gram282_run16_eq : (box36647_11_gram282_run8.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6806586547083a4526052874250618041)) = box36647_11_gram282_run16 := by decide +kernel

private def box36647_11_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram282_run16.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6))).map Grid.toRows)
private def box36647_11_gram282_run24 : Option (Grid 11) := box36647_11_gram282_run24Rows.map Grid.ofRows
private theorem box36647_11_gram282_run24_eq : (box36647_11_gram282_run16.bind (run row36647Orientation.signs 8 0xa482823082a632748654725443823270821043a885a682a6)) = box36647_11_gram282_run24 := by decide +kernel

private def box36647_11_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram282_run24.bind (run row36647Orientation.signs 4 0xa482823082a63274))).map Grid.toRows)
private def box36647_11_gram282_run32 : Option (Grid 11) := box36647_11_gram282_run32Rows.map Grid.ofRows
private theorem box36647_11_gram282_run32_eq : (box36647_11_gram282_run24.bind (run row36647Orientation.signs 4 0xa482823082a63274)) = box36647_11_gram282_run32 := by decide +kernel

private theorem box36647_11_gram282_run : box36647_11_gram280_right.bind (run row36647Orientation.signs 36 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265a1652165819495649164865461546152) = box36647_11_gram282_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265a1652165819495649164865461546152 box36647_11_gram282_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265 box36647_11_gram282_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa482823082a632748654725443823270821043a885a682a6806586547083a4526052874250618041 box36647_11_gram282_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa482823082a632748654725443823270821043a885a682a6 box36647_11_gram282_run24_eq (box36647_11_gram282_run32_eq))))

def box36647_11_gram282 : Tree 11 := .close 36 0xa482823082a632748654725443823270821043a885a682a6806586547083a45260528742506180415021821085a682a681a67495a2654265a1652165819495649164865461546152
private theorem box36647_11_gram282_checked : box36647_11_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram280_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram282_run (by decide +kernel)

def box36647_11_gram280 : Tree 11 := .split 13 0x85a68654605285a6865491544051502185a6216586a495646154 5 6 (112041907122222) box36647_11_gram281 box36647_11_gram282
private theorem box36647_11_gram280_checked : box36647_11_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram276_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram280_run box36647_11_gram280_left_eq box36647_11_gram280_right_eq box36647_11_gram281_checked box36647_11_gram282_checked

def box36647_11_gram276 : Tree 11 := .split 8 0x312021656152425121a6a46561949154 4 6 (-186899799350857) box36647_11_gram277 box36647_11_gram280
private theorem box36647_11_gram276_checked : box36647_11_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram275_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram276_run box36647_11_gram276_left_eq box36647_11_gram276_right_eq box36647_11_gram277_checked box36647_11_gram280_checked

private def box36647_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram275_right.bind (run row36647Orientation.signs 8 0xa0525021215442512165615221a66194915442659564))).map Grid.toRows)
private def box36647_11_gram283_run0 : Option (Grid 11) := box36647_11_gram283_run0Rows.map Grid.ofRows
private theorem box36647_11_gram283_run0_eq : (box36647_11_gram275_right.bind (run row36647Orientation.signs 8 0xa0525021215442512165615221a66194915442659564)) = box36647_11_gram283_run0 := by decide +kernel

private def box36647_11_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram283_run0.bind (run row36647Orientation.signs 3 0xa05250212154))).map Grid.toRows)
private def box36647_11_gram283_run8 : Option (Grid 11) := box36647_11_gram283_run8Rows.map Grid.ofRows
private theorem box36647_11_gram283_run8_eq : (box36647_11_gram283_run0.bind (run row36647Orientation.signs 3 0xa05250212154)) = box36647_11_gram283_run8 := by decide +kernel

private theorem box36647_11_gram283_run : box36647_11_gram275_right.bind (run row36647Orientation.signs 11 0xa0525021215442512165615221a66194915442659564) = box36647_11_gram283_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa0525021215442512165615221a66194915442659564 box36647_11_gram283_run0_eq (box36647_11_gram283_run8_eq)

private def box36647_11_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram283_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram283_left : Option (Grid 11) := box36647_11_gram283_leftRows.map Grid.ofRows
private theorem box36647_11_gram283_left_eq : splitChild? row36647Orientation.signs box36647_11_gram283_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram283_left := by decide +kernel

private def box36647_11_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram283_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram283_right : Option (Grid 11) := box36647_11_gram283_rightRows.map Grid.ofRows
private theorem box36647_11_gram283_right_eq : splitChild? row36647Orientation.signs box36647_11_gram283_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram283_right := by decide +kernel

private def box36647_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram283_left.bind (run row36647Orientation.signs 3 0x85a686949864))).map Grid.toRows)
private def box36647_11_gram284_run0 : Option (Grid 11) := box36647_11_gram284_run0Rows.map Grid.ofRows
private theorem box36647_11_gram284_run0_eq : (box36647_11_gram283_left.bind (run row36647Orientation.signs 3 0x85a686949864)) = box36647_11_gram284_run0 := by decide +kernel

private theorem box36647_11_gram284_run : box36647_11_gram283_left.bind (run row36647Orientation.signs 3 0x85a686949864) = box36647_11_gram284_run0 :=
  box36647_11_gram284_run0_eq

private def box36647_11_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram284_run0 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram284_left : Option (Grid 11) := box36647_11_gram284_leftRows.map Grid.ofRows
private theorem box36647_11_gram284_left_eq : splitChild? row36647Orientation.signs box36647_11_gram284_run0 0 0 5 6 (112041907122222) false = box36647_11_gram284_left := by decide +kernel

private def box36647_11_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram284_run0 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram284_right : Option (Grid 11) := box36647_11_gram284_rightRows.map Grid.ofRows
private theorem box36647_11_gram284_right_eq : splitChild? row36647Orientation.signs box36647_11_gram284_run0 0 0 5 6 (112041907122222) true = box36647_11_gram284_right := by decide +kernel

private def box36647_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram284_left.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a67495a465a26521659564865461546152))).map Grid.toRows)
private def box36647_11_gram285_run0 : Option (Grid 11) := box36647_11_gram285_run0Rows.map Grid.ofRows
private theorem box36647_11_gram285_run0_eq : (box36647_11_gram284_left.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a67495a465a26521659564865461546152)) = box36647_11_gram285_run0 := by decide +kernel

private def box36647_11_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run0.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a6))).map Grid.toRows)
private def box36647_11_gram285_run8 : Option (Grid 11) := box36647_11_gram285_run8Rows.map Grid.ofRows
private theorem box36647_11_gram285_run8_eq : (box36647_11_gram285_run0.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a6)) = box36647_11_gram285_run8 := by decide +kernel

private def box36647_11_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run8.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a6))).map Grid.toRows)
private def box36647_11_gram285_run16 : Option (Grid 11) := box36647_11_gram285_run16Rows.map Grid.ofRows
private theorem box36647_11_gram285_run16_eq : (box36647_11_gram285_run8.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a6)) = box36647_11_gram285_run16 := by decide +kernel

private def box36647_11_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run16.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154))).map Grid.toRows)
private def box36647_11_gram285_run24 : Option (Grid 11) := box36647_11_gram285_run24Rows.map Grid.ofRows
private theorem box36647_11_gram285_run24_eq : (box36647_11_gram285_run16.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154)) = box36647_11_gram285_run24 := by decide +kernel

private def box36647_11_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run24.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a452))).map Grid.toRows)
private def box36647_11_gram285_run32 : Option (Grid 11) := box36647_11_gram285_run32Rows.map Grid.ofRows
private theorem box36647_11_gram285_run32_eq : (box36647_11_gram285_run24.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a452)) = box36647_11_gram285_run32 := by decide +kernel

private def box36647_11_gram285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run32.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a4528742745180417120))).map Grid.toRows)
private def box36647_11_gram285_run40 : Option (Grid 11) := box36647_11_gram285_run40Rows.map Grid.ofRows
private theorem box36647_11_gram285_run40_eq : (box36647_11_gram285_run32.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a4528742745180417120)) = box36647_11_gram285_run40 := by decide +kernel

private def box36647_11_gram285_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run40.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654))).map Grid.toRows)
private def box36647_11_gram285_run48 : Option (Grid 11) := box36647_11_gram285_run48Rows.map Grid.ofRows
private theorem box36647_11_gram285_run48_eq : (box36647_11_gram285_run40.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654)) = box36647_11_gram285_run48 := by decide +kernel

private def box36647_11_gram285_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run48.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a452))).map Grid.toRows)
private def box36647_11_gram285_run56 : Option (Grid 11) := box36647_11_gram285_run56Rows.map Grid.ofRows
private theorem box36647_11_gram285_run56_eq : (box36647_11_gram285_run48.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a452)) = box36647_11_gram285_run56 := by decide +kernel

private def box36647_11_gram285_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run56.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a67083938287427451804150213270712082107254715421547083407287427451804171209864875486549254725481547083407287427451804171208210))).map Grid.toRows)
private def box36647_11_gram285_run64 : Option (Grid 11) := box36647_11_gram285_run64Rows.map Grid.ofRows
private theorem box36647_11_gram285_run64_eq : (box36647_11_gram285_run56.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a67083938287427451804150213270712082107254715421547083407287427451804171209864875486549254725481547083407287427451804171208210)) = box36647_11_gram285_run64 := by decide +kernel

private def box36647_11_gram285_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run64.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a670839382874274518041502132707120821072547154215470834072874274518041712098648754865492547254))).map Grid.toRows)
private def box36647_11_gram285_run72 : Option (Grid 11) := box36647_11_gram285_run72Rows.map Grid.ofRows
private theorem box36647_11_gram285_run72_eq : (box36647_11_gram285_run64.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a670839382874274518041502132707120821072547154215470834072874274518041712098648754865492547254)) = box36647_11_gram285_run72 := by decide +kernel

private def box36647_11_gram285_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run72.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742))).map Grid.toRows)
private def box36647_11_gram285_run80 : Option (Grid 11) := box36647_11_gram285_run80Rows.map Grid.ofRows
private theorem box36647_11_gram285_run80_eq : (box36647_11_gram285_run72.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742)) = box36647_11_gram285_run80 := by decide +kernel

private def box36647_11_gram285_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run80.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a67083938287427451804150213270))).map Grid.toRows)
private def box36647_11_gram285_run88 : Option (Grid 11) := box36647_11_gram285_run88Rows.map Grid.ofRows
private theorem box36647_11_gram285_run88_eq : (box36647_11_gram285_run80.bind (run row36647Orientation.signs 8 0x539782a6438586549354725432547083438287427451327071208210539785a67083938287427451804150213270)) = box36647_11_gram285_run88 := by decide +kernel

private def box36647_11_gram285_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run88.bind (run row36647Orientation.signs 8 0x539782a64385865493547254325470834382874274513270712082105397))).map Grid.toRows)
private def box36647_11_gram285_run96 : Option (Grid 11) := box36647_11_gram285_run96Rows.map Grid.ofRows
private theorem box36647_11_gram285_run96_eq : (box36647_11_gram285_run88.bind (run row36647Orientation.signs 8 0x539782a64385865493547254325470834382874274513270712082105397)) = box36647_11_gram285_run96 := by decide +kernel

private def box36647_11_gram285_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_run96.bind (run row36647Orientation.signs 7 0x539782a643858654935472543254))).map Grid.toRows)
private def box36647_11_gram285_run104 : Option (Grid 11) := box36647_11_gram285_run104Rows.map Grid.ofRows
private theorem box36647_11_gram285_run104_eq : (box36647_11_gram285_run96.bind (run row36647Orientation.signs 7 0x539782a643858654935472543254)) = box36647_11_gram285_run104 := by decide +kernel

private theorem box36647_11_gram285_run : box36647_11_gram284_left.bind (run row36647Orientation.signs 111 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a67495a465a26521659564865461546152) = box36647_11_gram285_run104 :=
  run_from_eq row36647Orientation.signs 8 103 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a67495a465a26521659564865461546152 box36647_11_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 95 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a6 box36647_11_gram285_run8_eq (run_from_eq row36647Orientation.signs 8 87 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a6 box36647_11_gram285_run16_eq (run_from_eq row36647Orientation.signs 8 79 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154 box36647_11_gram285_run24_eq (run_from_eq row36647Orientation.signs 8 71 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a452 box36647_11_gram285_run32_eq (run_from_eq row36647Orientation.signs 8 63 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a4528742745180417120 box36647_11_gram285_run40_eq (run_from_eq row36647Orientation.signs 8 55 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654 box36647_11_gram285_run48_eq (run_from_eq row36647Orientation.signs 8 47 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a452 box36647_11_gram285_run56_eq (run_from_eq row36647Orientation.signs 8 39 0x539782a6438586549354725432547083438287427451327071208210539785a67083938287427451804150213270712082107254715421547083407287427451804171209864875486549254725481547083407287427451804171208210 box36647_11_gram285_run64_eq (run_from_eq row36647Orientation.signs 8 31 0x539782a6438586549354725432547083438287427451327071208210539785a670839382874274518041502132707120821072547154215470834072874274518041712098648754865492547254 box36647_11_gram285_run72_eq (run_from_eq row36647Orientation.signs 8 23 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742 box36647_11_gram285_run80_eq (run_from_eq row36647Orientation.signs 8 15 0x539782a6438586549354725432547083438287427451327071208210539785a67083938287427451804150213270 box36647_11_gram285_run88_eq (run_from_eq row36647Orientation.signs 8 7 0x539782a64385865493547254325470834382874274513270712082105397 box36647_11_gram285_run96_eq (box36647_11_gram285_run104_eq)))))))))))))

private def box36647_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram285_run104 0 0 4 5 (43422172579306) false).map Grid.toRows)
private def box36647_11_gram285_left : Option (Grid 11) := box36647_11_gram285_leftRows.map Grid.ofRows
private theorem box36647_11_gram285_left_eq : splitChild? row36647Orientation.signs box36647_11_gram285_run104 0 0 4 5 (43422172579306) false = box36647_11_gram285_left := by decide +kernel

private def box36647_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram285_run104 0 0 4 5 (43422172579306) true).map Grid.toRows)
private def box36647_11_gram285_right : Option (Grid 11) := box36647_11_gram285_rightRows.map Grid.ofRows
private theorem box36647_11_gram285_right_eq : splitChild? row36647Orientation.signs box36647_11_gram285_run104 0 0 4 5 (43422172579306) true = box36647_11_gram285_right := by decide +kernel

private def box36647_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_left.bind (run row36647Orientation.signs 8 0x53203210539731979375917571657694918495749564935432548154615421545083438285425342745142513270823071203120))).map Grid.toRows)
private def box36647_11_gram286_run0 : Option (Grid 11) := box36647_11_gram286_run0Rows.map Grid.ofRows
private theorem box36647_11_gram286_run0_eq : (box36647_11_gram285_left.bind (run row36647Orientation.signs 8 0x53203210539731979375917571657694918495749564935432548154615421545083438285425342745142513270823071203120)) = box36647_11_gram286_run0 := by decide +kernel

private def box36647_11_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram286_run0.bind (run row36647Orientation.signs 8 0x532032105397319793759175716576949184957495649354325481546154215450834382))).map Grid.toRows)
private def box36647_11_gram286_run8 : Option (Grid 11) := box36647_11_gram286_run8Rows.map Grid.ofRows
private theorem box36647_11_gram286_run8_eq : (box36647_11_gram286_run0.bind (run row36647Orientation.signs 8 0x532032105397319793759175716576949184957495649354325481546154215450834382)) = box36647_11_gram286_run8 := by decide +kernel

private def box36647_11_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram286_run8.bind (run row36647Orientation.signs 8 0x5320321053973197937591757165769491849574))).map Grid.toRows)
private def box36647_11_gram286_run16 : Option (Grid 11) := box36647_11_gram286_run16Rows.map Grid.ofRows
private theorem box36647_11_gram286_run16_eq : (box36647_11_gram286_run8.bind (run row36647Orientation.signs 8 0x5320321053973197937591757165769491849574)) = box36647_11_gram286_run16 := by decide +kernel

private def box36647_11_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram286_run16.bind (run row36647Orientation.signs 2 0x53203210))).map Grid.toRows)
private def box36647_11_gram286_run24 : Option (Grid 11) := box36647_11_gram286_run24Rows.map Grid.ofRows
private theorem box36647_11_gram286_run24_eq : (box36647_11_gram286_run16.bind (run row36647Orientation.signs 2 0x53203210)) = box36647_11_gram286_run24 := by decide +kernel

private theorem box36647_11_gram286_run : box36647_11_gram285_left.bind (run row36647Orientation.signs 26 0x53203210539731979375917571657694918495749564935432548154615421545083438285425342745142513270823071203120) = box36647_11_gram286_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x53203210539731979375917571657694918495749564935432548154615421545083438285425342745142513270823071203120 box36647_11_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x532032105397319793759175716576949184957495649354325481546154215450834382 box36647_11_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x5320321053973197937591757165769491849574 box36647_11_gram286_run16_eq (box36647_11_gram286_run24_eq)))

def box36647_11_gram286 : Tree 11 := .close 26 0x53203210539731979375917571657694918495749564935432548154615421545083438285425342745142513270823071203120
private theorem box36647_11_gram286_checked : box36647_11_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram285_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram286_run (by decide +kernel)

private def box36647_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram285_right.bind (run row36647Orientation.signs 4 0x5497956474517120))).map Grid.toRows)
private def box36647_11_gram287_run0 : Option (Grid 11) := box36647_11_gram287_run0Rows.map Grid.ofRows
private theorem box36647_11_gram287_run0_eq : (box36647_11_gram285_right.bind (run row36647Orientation.signs 4 0x5497956474517120)) = box36647_11_gram287_run0 := by decide +kernel

private theorem box36647_11_gram287_run : box36647_11_gram285_right.bind (run row36647Orientation.signs 4 0x5497956474517120) = box36647_11_gram287_run0 :=
  box36647_11_gram287_run0_eq

def box36647_11_gram287 : Tree 11 := .close 4 0x5497956474517120
private theorem box36647_11_gram287_checked : box36647_11_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram285_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram287_run (by decide +kernel)

def box36647_11_gram285 : Tree 11 := .split 111 0x539782a6438586549354725432547083438287427451327071208210539785a6708393828742745180415021327071208210725471542154708340728742745180417120986487548654925472548154708340728742745180417120821043a885a682a642a6725470834072a4528742745180417120821042a687548654725470834072a452874274518041712085a682a642a68754865481547083a45240518041502185a68754865472548154215485a642a68654a4524051502185a642a68654a45285a642a6865485a681a67495a465a26521659564865461546152 4 5 (43422172579306) box36647_11_gram286 box36647_11_gram287
private theorem box36647_11_gram285_checked : box36647_11_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram284_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram285_run box36647_11_gram285_left_eq box36647_11_gram285_right_eq box36647_11_gram286_checked box36647_11_gram287_checked

private def box36647_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram284_right.bind (run row36647Orientation.signs 8 0x85a68654815485a6865485a6865485a6865442a660524051502185a681a67495a465a2652165956461546152))).map Grid.toRows)
private def box36647_11_gram288_run0 : Option (Grid 11) := box36647_11_gram288_run0Rows.map Grid.ofRows
private theorem box36647_11_gram288_run0_eq : (box36647_11_gram284_right.bind (run row36647Orientation.signs 8 0x85a68654815485a6865485a6865485a6865442a660524051502185a681a67495a465a2652165956461546152)) = box36647_11_gram288_run0 := by decide +kernel

private def box36647_11_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram288_run0.bind (run row36647Orientation.signs 8 0x85a68654815485a6865485a6865485a6865442a660524051502185a6))).map Grid.toRows)
private def box36647_11_gram288_run8 : Option (Grid 11) := box36647_11_gram288_run8Rows.map Grid.ofRows
private theorem box36647_11_gram288_run8_eq : (box36647_11_gram288_run0.bind (run row36647Orientation.signs 8 0x85a68654815485a6865485a6865485a6865442a660524051502185a6)) = box36647_11_gram288_run8 := by decide +kernel

private def box36647_11_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram288_run8.bind (run row36647Orientation.signs 6 0x85a68654815485a6865485a6))).map Grid.toRows)
private def box36647_11_gram288_run16 : Option (Grid 11) := box36647_11_gram288_run16Rows.map Grid.ofRows
private theorem box36647_11_gram288_run16_eq : (box36647_11_gram288_run8.bind (run row36647Orientation.signs 6 0x85a68654815485a6865485a6)) = box36647_11_gram288_run16 := by decide +kernel

private theorem box36647_11_gram288_run : box36647_11_gram284_right.bind (run row36647Orientation.signs 22 0x85a68654815485a6865485a6865485a6865442a660524051502185a681a67495a465a2652165956461546152) = box36647_11_gram288_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a68654815485a6865485a6865485a6865442a660524051502185a681a67495a465a2652165956461546152 box36647_11_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a68654815485a6865485a6865485a6865442a660524051502185a6 box36647_11_gram288_run8_eq (box36647_11_gram288_run16_eq))

private def box36647_11_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram288_run16 0 0 4 5 (43422172579306) false).map Grid.toRows)
private def box36647_11_gram288_left : Option (Grid 11) := box36647_11_gram288_leftRows.map Grid.ofRows
private theorem box36647_11_gram288_left_eq : splitChild? row36647Orientation.signs box36647_11_gram288_run16 0 0 4 5 (43422172579306) false = box36647_11_gram288_left := by decide +kernel

private def box36647_11_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram288_run16 0 0 4 5 (43422172579306) true).map Grid.toRows)
private def box36647_11_gram288_right : Option (Grid 11) := box36647_11_gram288_rightRows.map Grid.ofRows
private theorem box36647_11_gram288_right_eq : splitChild? row36647Orientation.signs box36647_11_gram288_run16 0 0 4 5 (43422172579306) true = box36647_11_gram288_right := by decide +kernel

private def box36647_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram288_left.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265a1652165956498548654815461548041))).map Grid.toRows)
private def box36647_11_gram289_run0 : Option (Grid 11) := box36647_11_gram289_run0Rows.map Grid.ofRows
private theorem box36647_11_gram289_run0_eq : (box36647_11_gram288_left.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265a1652165956498548654815461548041)) = box36647_11_gram289_run0 := by decide +kernel

private def box36647_11_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram289_run0.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265))).map Grid.toRows)
private def box36647_11_gram289_run8 : Option (Grid 11) := box36647_11_gram289_run8Rows.map Grid.ofRows
private theorem box36647_11_gram289_run8_eq : (box36647_11_gram289_run0.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265)) = box36647_11_gram289_run8 := by decide +kernel

private def box36647_11_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram289_run8.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a061))).map Grid.toRows)
private def box36647_11_gram289_run16 : Option (Grid 11) := box36647_11_gram289_run16Rows.map Grid.ofRows
private theorem box36647_11_gram289_run16_eq : (box36647_11_gram289_run8.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a061)) = box36647_11_gram289_run16 := by decide +kernel

private def box36647_11_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram289_run16.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a961706150218210765492547254))).map Grid.toRows)
private def box36647_11_gram289_run24 : Option (Grid 11) := box36647_11_gram289_run24Rows.map Grid.ofRows
private theorem box36647_11_gram289_run24_eq : (box36647_11_gram289_run16.bind (run row36647Orientation.signs 8 0x40a8a0984085805480739072407287424081a961706150218210765492547254)) = box36647_11_gram289_run24 := by decide +kernel

private def box36647_11_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram289_run24.bind (run row36647Orientation.signs 8 0x40a8a098408580548073907240728742))).map Grid.toRows)
private def box36647_11_gram289_run32 : Option (Grid 11) := box36647_11_gram289_run32Rows.map Grid.ofRows
private theorem box36647_11_gram289_run32_eq : (box36647_11_gram289_run24.bind (run row36647Orientation.signs 8 0x40a8a098408580548073907240728742)) = box36647_11_gram289_run32 := by decide +kernel

private theorem box36647_11_gram289_run : box36647_11_gram288_left.bind (run row36647Orientation.signs 40 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265a1652165956498548654815461548041) = box36647_11_gram289_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265a1652165956498548654815461548041 box36647_11_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265 box36647_11_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a061 box36647_11_gram289_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a0984085805480739072407287424081a961706150218210765492547254 box36647_11_gram289_run24_eq (box36647_11_gram289_run32_eq))))

def box36647_11_gram289 : Tree 11 := .close 40 0x40a8a0984085805480739072407287424081a9617061502182107654925472549154815471542154708360528742a06150618041a021821085a67495a4654265a1652165956498548654815461548041
private theorem box36647_11_gram289_checked : box36647_11_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram288_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram289_run (by decide +kernel)

private def box36647_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram288_right.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a165216595647254915481546154a45242518041))).map Grid.toRows)
private def box36647_11_gram290_run0 : Option (Grid 11) := box36647_11_gram290_run0Rows.map Grid.ofRows
private theorem box36647_11_gram290_run0_eq : (box36647_11_gram288_right.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a165216595647254915481546154a45242518041)) = box36647_11_gram290_run0 := by decide +kernel

private def box36647_11_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run0.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a1652165))).map Grid.toRows)
private def box36647_11_gram290_run8 : Option (Grid 11) := box36647_11_gram290_run8Rows.map Grid.ofRows
private theorem box36647_11_gram290_run8_eq : (box36647_11_gram290_run0.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a1652165)) = box36647_11_gram290_run8 := by decide +kernel

private def box36647_11_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run8.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041))).map Grid.toRows)
private def box36647_11_gram290_run16 : Option (Grid 11) := box36647_11_gram290_run16Rows.map Grid.ofRows
private theorem box36647_11_gram290_run16_eq : (box36647_11_gram290_run8.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041)) = box36647_11_gram290_run16 := by decide +kernel

private def box36647_11_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run16.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452))).map Grid.toRows)
private def box36647_11_gram290_run24 : Option (Grid 11) := box36647_11_gram290_run24Rows.map Grid.ofRows
private theorem box36647_11_gram290_run24_eq : (box36647_11_gram290_run16.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452)) = box36647_11_gram290_run24 := by decide +kernel

private def box36647_11_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run24.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a084))).map Grid.toRows)
private def box36647_11_gram290_run32 : Option (Grid 11) := box36647_11_gram290_run32Rows.map Grid.ofRows
private theorem box36647_11_gram290_run32_eq : (box36647_11_gram290_run24.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a084)) = box36647_11_gram290_run32 := by decide +kernel

private def box36647_11_gram290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run32.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961))).map Grid.toRows)
private def box36647_11_gram290_run40 : Option (Grid 11) := box36647_11_gram290_run40Rows.map Grid.ofRows
private theorem box36647_11_gram290_run40_eq : (box36647_11_gram290_run32.bind (run row36647Orientation.signs 8 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961)) = box36647_11_gram290_run40 := by decide +kernel

private def box36647_11_gram290_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run40.bind (run row36647Orientation.signs 8 0x40737043748243827082437280724072874287324051827032708730))).map Grid.toRows)
private def box36647_11_gram290_run48 : Option (Grid 11) := box36647_11_gram290_run48Rows.map Grid.ofRows
private theorem box36647_11_gram290_run48_eq : (box36647_11_gram290_run40.bind (run row36647Orientation.signs 8 0x40737043748243827082437280724072874287324051827032708730)) = box36647_11_gram290_run48 := by decide +kernel

private def box36647_11_gram290_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram290_run48.bind (run row36647Orientation.signs 6 0x407370437482438270824372))).map Grid.toRows)
private def box36647_11_gram290_run56 : Option (Grid 11) := box36647_11_gram290_run56Rows.map Grid.ofRows
private theorem box36647_11_gram290_run56_eq : (box36647_11_gram290_run48.bind (run row36647Orientation.signs 6 0x407370437482438270824372)) = box36647_11_gram290_run56 := by decide +kernel

private theorem box36647_11_gram290_run : box36647_11_gram288_right.bind (run row36647Orientation.signs 62 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a165216595647254915481546154a45242518041) = box36647_11_gram290_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a165216595647254915481546154a45242518041 box36647_11_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a1652165 box36647_11_gram290_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041 box36647_11_gram290_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452 box36647_11_gram290_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a084 box36647_11_gram290_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961 box36647_11_gram290_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x40737043748243827082437280724072874287324051827032708730 box36647_11_gram290_run48_eq (box36647_11_gram290_run56_eq)))))))

def box36647_11_gram290 : Tree 11 := .close 62 0x4073704374824382708243728072407287428732405182703270873082a9509742a672547083874290a1a961706174518041712082a990a89085a0849854875476547254915471547083a452605287424081a9615061405190418041a0215021821042a67495a465a165216595647254915481546154a45242518041
private theorem box36647_11_gram290_checked : box36647_11_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram288_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram290_run (by decide +kernel)

def box36647_11_gram288 : Tree 11 := .split 22 0x85a68654815485a6865485a6865485a6865442a660524051502185a681a67495a465a2652165956461546152 4 5 (43422172579306) box36647_11_gram289 box36647_11_gram290
private theorem box36647_11_gram288_checked : box36647_11_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram284_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram288_run box36647_11_gram288_left_eq box36647_11_gram288_right_eq box36647_11_gram289_checked box36647_11_gram290_checked

def box36647_11_gram284 : Tree 11 := .split 3 0x85a686949864 5 6 (112041907122222) box36647_11_gram285 box36647_11_gram288
private theorem box36647_11_gram284_checked : box36647_11_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram283_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram284_run box36647_11_gram284_left_eq box36647_11_gram284_right_eq box36647_11_gram285_checked box36647_11_gram288_checked

private def box36647_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram283_right.bind (run row36647Orientation.signs 8 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154a45242a67495a465a165a96495646154))).map Grid.toRows)
private def box36647_11_gram291_run0 : Option (Grid 11) := box36647_11_gram291_run0Rows.map Grid.ofRows
private theorem box36647_11_gram291_run0_eq : (box36647_11_gram283_right.bind (run row36647Orientation.signs 8 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154a45242a67495a465a165a96495646154)) = box36647_11_gram291_run0 := by decide +kernel

private def box36647_11_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram291_run0.bind (run row36647Orientation.signs 8 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154))).map Grid.toRows)
private def box36647_11_gram291_run8 : Option (Grid 11) := box36647_11_gram291_run8Rows.map Grid.ofRows
private theorem box36647_11_gram291_run8_eq : (box36647_11_gram291_run0.bind (run row36647Orientation.signs 8 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154)) = box36647_11_gram291_run8 := by decide +kernel

private def box36647_11_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram291_run8.bind (run row36647Orientation.signs 7 0x72542154a4524051502185a642a6))).map Grid.toRows)
private def box36647_11_gram291_run16 : Option (Grid 11) := box36647_11_gram291_run16Rows.map Grid.ofRows
private theorem box36647_11_gram291_run16_eq : (box36647_11_gram291_run8.bind (run row36647Orientation.signs 7 0x72542154a4524051502185a642a6)) = box36647_11_gram291_run16 := by decide +kernel

private theorem box36647_11_gram291_run : box36647_11_gram283_right.bind (run row36647Orientation.signs 23 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154a45242a67495a465a165a96495646154) = box36647_11_gram291_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154a45242a67495a465a165a96495646154 box36647_11_gram291_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154 box36647_11_gram291_run8_eq (box36647_11_gram291_run16_eq))

private def box36647_11_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram291_run16 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram291_left : Option (Grid 11) := box36647_11_gram291_leftRows.map Grid.ofRows
private theorem box36647_11_gram291_left_eq : splitChild? row36647Orientation.signs box36647_11_gram291_run16 0 0 5 6 (112041907122222) false = box36647_11_gram291_left := by decide +kernel

private def box36647_11_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram291_run16 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram291_right : Option (Grid 11) := box36647_11_gram291_rightRows.map Grid.ofRows
private theorem box36647_11_gram291_right_eq : splitChild? row36647Orientation.signs box36647_11_gram291_run16 0 0 5 6 (112041907122222) true = box36647_11_gram291_right := by decide +kernel

private def box36647_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram291_left.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a165819495649164865461546152405180415021))).map Grid.toRows)
private def box36647_11_gram292_run0 : Option (Grid 11) := box36647_11_gram292_run0Rows.map Grid.ofRows
private theorem box36647_11_gram292_run0_eq : (box36647_11_gram291_left.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a165819495649164865461546152405180415021)) = box36647_11_gram292_run0 := by decide +kernel

private def box36647_11_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram292_run0.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a1658194))).map Grid.toRows)
private def box36647_11_gram292_run8 : Option (Grid 11) := box36647_11_gram292_run8Rows.map Grid.ofRows
private theorem box36647_11_gram292_run8_eq : (box36647_11_gram292_run0.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a1658194)) = box36647_11_gram292_run8 := by decide +kernel

private def box36647_11_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram292_run8.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a0218210))).map Grid.toRows)
private def box36647_11_gram292_run16 : Option (Grid 11) := box36647_11_gram292_run16Rows.map Grid.ofRows
private theorem box36647_11_gram292_run16_eq : (box36647_11_gram292_run8.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a0218210)) = box36647_11_gram292_run16 := by decide +kernel

private def box36647_11_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram292_run16.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a4528742))).map Grid.toRows)
private def box36647_11_gram292_run24 : Option (Grid 11) := box36647_11_gram292_run24Rows.map Grid.ofRows
private theorem box36647_11_gram292_run24_eq : (box36647_11_gram292_run16.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a4528742)) = box36647_11_gram292_run24 := by decide +kernel

private def box36647_11_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram292_run24.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6))).map Grid.toRows)
private def box36647_11_gram292_run32 : Option (Grid 11) := box36647_11_gram292_run32Rows.map Grid.ofRows
private theorem box36647_11_gram292_run32_eq : (box36647_11_gram292_run24.bind (run row36647Orientation.signs 8 0x7043749243824372407270427451405132707120821082a9509742a6)) = box36647_11_gram292_run32 := by decide +kernel

private def box36647_11_gram292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram292_run32.bind (run row36647Orientation.signs 6 0x704374924382437240727042))).map Grid.toRows)
private def box36647_11_gram292_run40 : Option (Grid 11) := box36647_11_gram292_run40Rows.map Grid.ofRows
private theorem box36647_11_gram292_run40_eq : (box36647_11_gram292_run32.bind (run row36647Orientation.signs 6 0x704374924382437240727042)) = box36647_11_gram292_run40 := by decide +kernel

private theorem box36647_11_gram292_run : box36647_11_gram291_left.bind (run row36647Orientation.signs 46 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a165819495649164865461546152405180415021) = box36647_11_gram292_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a165819495649164865461546152405180415021 box36647_11_gram292_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a1658194 box36647_11_gram292_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a0218210 box36647_11_gram292_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a4528742 box36647_11_gram292_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x7043749243824372407270427451405132707120821082a9509742a6 box36647_11_gram292_run32_eq (box36647_11_gram292_run40_eq)))))

def box36647_11_gram292 : Tree 11 := .close 46 0x7043749243824372407270427451405132707120821082a9509742a6749598649254725471547083a452874286a190a1a961954190418041a021821082a642a681a67495a465a265a165819495649164865461546152405180415021
private theorem box36647_11_gram292_checked : box36647_11_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram291_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram292_run (by decide +kernel)

private def box36647_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram291_right.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a165216581949864956491646154615260528041))).map Grid.toRows)
private def box36647_11_gram293_run0 : Option (Grid 11) := box36647_11_gram293_run0Rows.map Grid.ofRows
private theorem box36647_11_gram293_run0_eq : (box36647_11_gram291_right.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a165216581949864956491646154615260528041)) = box36647_11_gram293_run0 := by decide +kernel

private def box36647_11_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run0.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a1652165))).map Grid.toRows)
private def box36647_11_gram293_run8 : Option (Grid 11) := box36647_11_gram293_run8Rows.map Grid.ofRows
private theorem box36647_11_gram293_run8_eq : (box36647_11_gram293_run0.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a1652165)) = box36647_11_gram293_run8 := by decide +kernel

private def box36647_11_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run8.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a6))).map Grid.toRows)
private def box36647_11_gram293_run16 : Option (Grid 11) := box36647_11_gram293_run16Rows.map Grid.ofRows
private theorem box36647_11_gram293_run16_eq : (box36647_11_gram293_run8.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a6)) = box36647_11_gram293_run16 := by decide +kernel

private def box36647_11_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run16.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961))).map Grid.toRows)
private def box36647_11_gram293_run24 : Option (Grid 11) := box36647_11_gram293_run24Rows.map Grid.ofRows
private theorem box36647_11_gram293_run24_eq : (box36647_11_gram293_run16.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961)) = box36647_11_gram293_run24 := by decide +kernel

private def box36647_11_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run24.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254))).map Grid.toRows)
private def box36647_11_gram293_run32 : Option (Grid 11) := box36647_11_gram293_run32Rows.map Grid.ofRows
private theorem box36647_11_gram293_run32_eq : (box36647_11_gram293_run24.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254)) = box36647_11_gram293_run32 := by decide +kernel

private def box36647_11_gram293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run32.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195))).map Grid.toRows)
private def box36647_11_gram293_run40 : Option (Grid 11) := box36647_11_gram293_run40Rows.map Grid.ofRows
private theorem box36647_11_gram293_run40_eq : (box36647_11_gram293_run32.bind (run row36647Orientation.signs 8 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195)) = box36647_11_gram293_run40 := by decide +kernel

private def box36647_11_gram293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run40.bind (run row36647Orientation.signs 8 0x70547083408380734382407287427061765174518041))).map Grid.toRows)
private def box36647_11_gram293_run48 : Option (Grid 11) := box36647_11_gram293_run48Rows.map Grid.ofRows
private theorem box36647_11_gram293_run48_eq : (box36647_11_gram293_run40.bind (run row36647Orientation.signs 8 0x70547083408380734382407287427061765174518041)) = box36647_11_gram293_run48 := by decide +kernel

private def box36647_11_gram293_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram293_run48.bind (run row36647Orientation.signs 3 0x705470834083))).map Grid.toRows)
private def box36647_11_gram293_run56 : Option (Grid 11) := box36647_11_gram293_run56Rows.map Grid.ofRows
private theorem box36647_11_gram293_run56_eq : (box36647_11_gram293_run48.bind (run row36647Orientation.signs 3 0x705470834083)) = box36647_11_gram293_run56 := by decide +kernel

private theorem box36647_11_gram293_run : box36647_11_gram291_right.bind (run row36647Orientation.signs 59 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a165216581949864956491646154615260528041) = box36647_11_gram293_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a165216581949864956491646154615260528041 box36647_11_gram293_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a1652165 box36647_11_gram293_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a6 box36647_11_gram293_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961 box36647_11_gram293_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254 box36647_11_gram293_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195 box36647_11_gram293_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083408380734382407287427061765174518041 box36647_11_gram293_run48_eq (box36647_11_gram293_run56_eq)))))))

def box36647_11_gram293 : Tree 11 := .close 59 0x705470834083807343824072874270617651745180417120821082a943a842a681a674957195a4658694819495649164985486549254725491547083a452645260528742a961506140519541854180415021821085a682a642a681a67495a465a265a165216581949864956491646154615260528041
private theorem box36647_11_gram293_checked : box36647_11_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram293_run (by decide +kernel)

def box36647_11_gram291 : Tree 11 := .split 23 0x72542154a4524051502185a642a62154a45242a681a686a4a45242a69154a45242a67495a465a165a96495646154 5 6 (112041907122222) box36647_11_gram292 box36647_11_gram293
private theorem box36647_11_gram291_checked : box36647_11_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram291_run box36647_11_gram291_left_eq box36647_11_gram291_right_eq box36647_11_gram292_checked box36647_11_gram293_checked

def box36647_11_gram283 : Tree 11 := .split 11 0xa0525021215442512165615221a66194915442659564 4 6 (-186899799350857) box36647_11_gram284 box36647_11_gram291
private theorem box36647_11_gram283_checked : box36647_11_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram275_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram283_run box36647_11_gram283_left_eq box36647_11_gram283_right_eq box36647_11_gram284_checked box36647_11_gram291_checked

def box36647_11_gram275 : Tree 11 := .split 3 0x42a6a2659564 4 5 (37184014893587) box36647_11_gram276 box36647_11_gram283
theorem box36647_11_gram275_checked : box36647_11_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram274_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram275_run box36647_11_gram275_left_eq box36647_11_gram275_right_eq box36647_11_gram276_checked box36647_11_gram283_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
