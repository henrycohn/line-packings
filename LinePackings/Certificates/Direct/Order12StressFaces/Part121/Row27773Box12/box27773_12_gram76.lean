module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram60_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_12_gram76_run0 : Option (Grid 12) := box27773_12_gram76_run0Rows.map Grid.ofRows
private theorem box27773_12_gram76_run0_eq : (box27773_12_gram60_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_12_gram76_run0 := by decide +kernel

private theorem box27773_12_gram76_run : box27773_12_gram60_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_12_gram76_run0 :=
  box27773_12_gram76_run0_eq

private def box27773_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram76_run0 0 0 0 5 (141863825270063) false).map Grid.toRows)
private def box27773_12_gram76_left : Option (Grid 12) := box27773_12_gram76_leftRows.map Grid.ofRows
private theorem box27773_12_gram76_left_eq : splitChild? row27773Orientation.signs box27773_12_gram76_run0 0 0 0 5 (141863825270063) false = box27773_12_gram76_left := by decide +kernel

private def box27773_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram76_run0 0 0 0 5 (141863825270063) true).map Grid.toRows)
private def box27773_12_gram76_right : Option (Grid 12) := box27773_12_gram76_rightRows.map Grid.ofRows
private theorem box27773_12_gram76_right_eq : splitChild? row27773Orientation.signs box27773_12_gram76_run0 0 0 0 5 (141863825270063) true = box27773_12_gram76_right := by decide +kernel

private def box27773_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram76_left.bind (run row27773Orientation.signs 4 0xa295923191505210))).map Grid.toRows)
private def box27773_12_gram77_run0 : Option (Grid 12) := box27773_12_gram77_run0Rows.map Grid.ofRows
private theorem box27773_12_gram77_run0_eq : (box27773_12_gram76_left.bind (run row27773Orientation.signs 4 0xa295923191505210)) = box27773_12_gram77_run0 := by decide +kernel

private theorem box27773_12_gram77_run : box27773_12_gram76_left.bind (run row27773Orientation.signs 4 0xa295923191505210) = box27773_12_gram77_run0 :=
  box27773_12_gram77_run0_eq

private def box27773_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram77_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box27773_12_gram77_left : Option (Grid 12) := box27773_12_gram77_leftRows.map Grid.ofRows
private theorem box27773_12_gram77_left_eq : splitChild? row27773Orientation.signs box27773_12_gram77_run0 0 0 1 2 (74739318826375) false = box27773_12_gram77_left := by decide +kernel

private def box27773_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram77_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box27773_12_gram77_right : Option (Grid 12) := box27773_12_gram77_rightRows.map Grid.ofRows
private theorem box27773_12_gram77_right_eq : splitChild? row27773Orientation.signs box27773_12_gram77_run0 0 0 1 2 (74739318826375) true = box27773_12_gram77_right := by decide +kernel

private def box27773_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram77_left.bind (run row27773Orientation.signs 6 0xa621a281a265615282715210))).map Grid.toRows)
private def box27773_12_gram78_run0 : Option (Grid 12) := box27773_12_gram78_run0Rows.map Grid.ofRows
private theorem box27773_12_gram78_run0_eq : (box27773_12_gram77_left.bind (run row27773Orientation.signs 6 0xa621a281a265615282715210)) = box27773_12_gram78_run0 := by decide +kernel

private theorem box27773_12_gram78_run : box27773_12_gram77_left.bind (run row27773Orientation.signs 6 0xa621a281a265615282715210) = box27773_12_gram78_run0 :=
  box27773_12_gram78_run0_eq

private def box27773_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram78_run0 0 0 0 5 (130742704493633) false).map Grid.toRows)
private def box27773_12_gram78_left : Option (Grid 12) := box27773_12_gram78_leftRows.map Grid.ofRows
private theorem box27773_12_gram78_left_eq : splitChild? row27773Orientation.signs box27773_12_gram78_run0 0 0 0 5 (130742704493633) false = box27773_12_gram78_left := by decide +kernel

private def box27773_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram78_run0 0 0 0 5 (130742704493633) true).map Grid.toRows)
private def box27773_12_gram78_right : Option (Grid 12) := box27773_12_gram78_rightRows.map Grid.ofRows
private theorem box27773_12_gram78_right_eq : splitChild? row27773Orientation.signs box27773_12_gram78_run0 0 0 0 5 (130742704493633) true = box27773_12_gram78_right := by decide +kernel

private def box27773_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram78_left.bind (run row27773Orientation.signs 23 0x9053b4a0a450954073a8a0839053803282a1a721a32143509540a265a065b264b064905360524251405153105210))).map Grid.toRows)
private def box27773_12_gram79_run0 : Option (Grid 12) := box27773_12_gram79_run0Rows.map Grid.ofRows
private theorem box27773_12_gram79_run0_eq : (box27773_12_gram78_left.bind (run row27773Orientation.signs 23 0x9053b4a0a450954073a8a0839053803282a1a721a32143509540a265a065b264b064905360524251405153105210)) = box27773_12_gram79_run0 := by decide +kernel

private theorem box27773_12_gram79_run : box27773_12_gram78_left.bind (run row27773Orientation.signs 23 0x9053b4a0a450954073a8a0839053803282a1a721a32143509540a265a065b264b064905360524251405153105210) = box27773_12_gram79_run0 :=
  box27773_12_gram79_run0_eq

private def box27773_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram79_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27773_12_gram79_left : Option (Grid 12) := box27773_12_gram79_leftRows.map Grid.ofRows
private theorem box27773_12_gram79_left_eq : splitChild? row27773Orientation.signs box27773_12_gram79_run0 0 0 1 2 (66714125936055) false = box27773_12_gram79_left := by decide +kernel

private def box27773_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram79_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27773_12_gram79_right : Option (Grid 12) := box27773_12_gram79_rightRows.map Grid.ofRows
private theorem box27773_12_gram79_right_eq : splitChild? row27773Orientation.signs box27773_12_gram79_run0 0 0 1 2 (66714125936055) true = box27773_12_gram79_right := by decide +kernel

private def box27773_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram79_left.bind (run row27773Orientation.signs 19 0x105353a2a38282a1a28182717154a1527532a281827173a8a26571547532a721a32152103210))).map Grid.toRows)
private def box27773_12_gram80_run0 : Option (Grid 12) := box27773_12_gram80_run0Rows.map Grid.ofRows
private theorem box27773_12_gram80_run0_eq : (box27773_12_gram79_left.bind (run row27773Orientation.signs 19 0x105353a2a38282a1a28182717154a1527532a281827173a8a26571547532a721a32152103210)) = box27773_12_gram80_run0 := by decide +kernel

private theorem box27773_12_gram80_run : box27773_12_gram79_left.bind (run row27773Orientation.signs 19 0x105353a2a38282a1a28182717154a1527532a281827173a8a26571547532a721a32152103210) = box27773_12_gram80_run0 :=
  box27773_12_gram80_run0_eq

def box27773_12_gram80 : Tree 12 := .close 19 0x105353a2a38282a1a28182717154a1527532a281827173a8a26571547532a721a32152103210
private theorem box27773_12_gram80_checked : box27773_12_gram80.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram80_run (by decide +kernel)

private def box27773_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram79_right.bind (run row27773Orientation.signs 32 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b36275328132b49063b973a8b296b065b064b593b243b34282a1a721a3216321b490965064509640a265b264b06471549253b062615260527532a2814251732152103210))).map Grid.toRows)
private def box27773_12_gram81_run0 : Option (Grid 12) := box27773_12_gram81_run0Rows.map Grid.ofRows
private theorem box27773_12_gram81_run0_eq : (box27773_12_gram79_right.bind (run row27773Orientation.signs 32 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b36275328132b49063b973a8b296b065b064b593b243b34282a1a721a3216321b490965064509640a265b264b06471549253b062615260527532a2814251732152103210)) = box27773_12_gram81_run0 := by decide +kernel

private def box27773_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram81_run0.bind (run row27773Orientation.signs 24 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b3627532))).map Grid.toRows)
private def box27773_12_gram81_run32 : Option (Grid 12) := box27773_12_gram81_run32Rows.map Grid.ofRows
private theorem box27773_12_gram81_run32_eq : (box27773_12_gram81_run0.bind (run row27773Orientation.signs 24 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b3627532)) = box27773_12_gram81_run32 := by decide +kernel

private theorem box27773_12_gram81_run : box27773_12_gram79_right.bind (run row27773Orientation.signs 56 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b36275328132b49063b973a8b296b065b064b593b243b34282a1a721a3216321b490965064509640a265b264b06471549253b062615260527532a2814251732152103210) = box27773_12_gram81_run32 :=
  run_from_eq row27773Orientation.signs 32 24 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b36275328132b49063b973a8b296b065b064b593b243b34282a1a721a3216321b490965064509640a265b264b06471549253b062615260527532a2814251732152103210 box27773_12_gram81_run0_eq (box27773_12_gram81_run32_eq)

def box27773_12_gram81 : Tree 12 := .close 56 0xb2a5b265b593a2835263a382b562a352b342a281827142515321b49063b952b6b265b0657154b054b593b243b36275328132b49063b973a8b296b065b064b593b243b34282a1a721a3216321b490965064509640a265b264b06471549253b062615260527532a2814251732152103210
private theorem box27773_12_gram81_checked : box27773_12_gram81.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram81_run (by decide +kernel)

def box27773_12_gram79 : Tree 12 := .split 23 0x9053b4a0a450954073a8a0839053803282a1a721a32143509540a265a065b264b064905360524251405153105210 1 2 (66714125936055) box27773_12_gram80 box27773_12_gram81
private theorem box27773_12_gram79_checked : box27773_12_gram79.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram79_run box27773_12_gram79_left_eq box27773_12_gram79_right_eq box27773_12_gram80_checked box27773_12_gram81_checked

private def box27773_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram78_right.bind (run row27773Orientation.signs 25 0x9540b4a0a45073a8b264b064a065a0839053803282a1a721a3216021b4a0a4509540a265a065615260524251405153105210))).map Grid.toRows)
private def box27773_12_gram82_run0 : Option (Grid 12) := box27773_12_gram82_run0Rows.map Grid.ofRows
private theorem box27773_12_gram82_run0_eq : (box27773_12_gram78_right.bind (run row27773Orientation.signs 25 0x9540b4a0a45073a8b264b064a065a0839053803282a1a721a3216021b4a0a4509540a265a065615260524251405153105210)) = box27773_12_gram82_run0 := by decide +kernel

private theorem box27773_12_gram82_run : box27773_12_gram78_right.bind (run row27773Orientation.signs 25 0x9540b4a0a45073a8b264b064a065a0839053803282a1a721a3216021b4a0a4509540a265a065615260524251405153105210) = box27773_12_gram82_run0 :=
  box27773_12_gram82_run0_eq

private def box27773_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram82_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27773_12_gram82_left : Option (Grid 12) := box27773_12_gram82_leftRows.map Grid.ofRows
private theorem box27773_12_gram82_left_eq : splitChild? row27773Orientation.signs box27773_12_gram82_run0 0 0 1 2 (66714125936055) false = box27773_12_gram82_left := by decide +kernel

private def box27773_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram82_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27773_12_gram82_right : Option (Grid 12) := box27773_12_gram82_rightRows.map Grid.ofRows
private theorem box27773_12_gram82_right_eq : splitChild? row27773Orientation.signs box27773_12_gram82_run0 0 0 1 2 (66714125936055) true = box27773_12_gram82_right := by decide +kernel

private def box27773_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram82_left.bind (run row27773Orientation.signs 11 0x51747532713273a8a721a321a2657154753252103210))).map Grid.toRows)
private def box27773_12_gram83_run0 : Option (Grid 12) := box27773_12_gram83_run0Rows.map Grid.ofRows
private theorem box27773_12_gram83_run0_eq : (box27773_12_gram82_left.bind (run row27773Orientation.signs 11 0x51747532713273a8a721a321a2657154753252103210)) = box27773_12_gram83_run0 := by decide +kernel

private theorem box27773_12_gram83_run : box27773_12_gram82_left.bind (run row27773Orientation.signs 11 0x51747532713273a8a721a321a2657154753252103210) = box27773_12_gram83_run0 :=
  box27773_12_gram83_run0_eq

def box27773_12_gram83 : Tree 12 := .close 11 0x51747532713273a8a721a321a2657154753252103210
private theorem box27773_12_gram83_checked : box27773_12_gram83.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram83_run (by decide +kernel)

private def box27773_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram82_right.bind (run row27773Orientation.signs 25 0x52b6b593b243b342b490b296b065b064b593b243b34243216021b49096509640b0649253b062615260524251602152103210))).map Grid.toRows)
private def box27773_12_gram84_run0 : Option (Grid 12) := box27773_12_gram84_run0Rows.map Grid.ofRows
private theorem box27773_12_gram84_run0_eq : (box27773_12_gram82_right.bind (run row27773Orientation.signs 25 0x52b6b593b243b342b490b296b065b064b593b243b34243216021b49096509640b0649253b062615260524251602152103210)) = box27773_12_gram84_run0 := by decide +kernel

private theorem box27773_12_gram84_run : box27773_12_gram82_right.bind (run row27773Orientation.signs 25 0x52b6b593b243b342b490b296b065b064b593b243b34243216021b49096509640b0649253b062615260524251602152103210) = box27773_12_gram84_run0 :=
  box27773_12_gram84_run0_eq

def box27773_12_gram84 : Tree 12 := .close 25 0x52b6b593b243b342b490b296b065b064b593b243b34243216021b49096509640b0649253b062615260524251602152103210
private theorem box27773_12_gram84_checked : box27773_12_gram84.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram84_run (by decide +kernel)

def box27773_12_gram82 : Tree 12 := .split 25 0x9540b4a0a45073a8b264b064a065a0839053803282a1a721a3216021b4a0a4509540a265a065615260524251405153105210 1 2 (66714125936055) box27773_12_gram83 box27773_12_gram84
private theorem box27773_12_gram82_checked : box27773_12_gram82.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram82_run box27773_12_gram82_left_eq box27773_12_gram82_right_eq box27773_12_gram83_checked box27773_12_gram84_checked

def box27773_12_gram78 : Tree 12 := .split 6 0xa621a281a265615282715210 0 5 (130742704493633) box27773_12_gram79 box27773_12_gram82
private theorem box27773_12_gram78_checked : box27773_12_gram78.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram78_run box27773_12_gram78_left_eq box27773_12_gram78_right_eq box27773_12_gram79_checked box27773_12_gram82_checked

private def box27773_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram77_right.bind (run row27773Orientation.signs 9 0xa621a2818271a26561528231732152103210))).map Grid.toRows)
private def box27773_12_gram85_run0 : Option (Grid 12) := box27773_12_gram85_run0Rows.map Grid.ofRows
private theorem box27773_12_gram85_run0_eq : (box27773_12_gram77_right.bind (run row27773Orientation.signs 9 0xa621a2818271a26561528231732152103210)) = box27773_12_gram85_run0 := by decide +kernel

private theorem box27773_12_gram85_run : box27773_12_gram77_right.bind (run row27773Orientation.signs 9 0xa621a2818271a26561528231732152103210) = box27773_12_gram85_run0 :=
  box27773_12_gram85_run0_eq

private def box27773_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram85_run0 0 0 0 5 (130742704493633) false).map Grid.toRows)
private def box27773_12_gram85_left : Option (Grid 12) := box27773_12_gram85_leftRows.map Grid.ofRows
private theorem box27773_12_gram85_left_eq : splitChild? row27773Orientation.signs box27773_12_gram85_run0 0 0 0 5 (130742704493633) false = box27773_12_gram85_left := by decide +kernel

private def box27773_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram85_run0 0 0 0 5 (130742704493633) true).map Grid.toRows)
private def box27773_12_gram85_right : Option (Grid 12) := box27773_12_gram85_rightRows.map Grid.ofRows
private theorem box27773_12_gram85_right_eq : splitChild? row27773Orientation.signs box27773_12_gram85_run0 0 0 0 5 (130742704493633) true = box27773_12_gram85_right := by decide +kernel

private def box27773_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram85_left.bind (run row27773Orientation.signs 9 0x9053954090539540a2659053405153105210))).map Grid.toRows)
private def box27773_12_gram86_run0 : Option (Grid 12) := box27773_12_gram86_run0Rows.map Grid.ofRows
private theorem box27773_12_gram86_run0_eq : (box27773_12_gram85_left.bind (run row27773Orientation.signs 9 0x9053954090539540a2659053405153105210)) = box27773_12_gram86_run0 := by decide +kernel

private theorem box27773_12_gram86_run : box27773_12_gram85_left.bind (run row27773Orientation.signs 9 0x9053954090539540a2659053405153105210) = box27773_12_gram86_run0 :=
  box27773_12_gram86_run0_eq

private def box27773_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram86_run0 0 0 1 2 (82764511716694) false).map Grid.toRows)
private def box27773_12_gram86_left : Option (Grid 12) := box27773_12_gram86_leftRows.map Grid.ofRows
private theorem box27773_12_gram86_left_eq : splitChild? row27773Orientation.signs box27773_12_gram86_run0 0 0 1 2 (82764511716694) false = box27773_12_gram86_left := by decide +kernel

private def box27773_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram86_run0 0 0 1 2 (82764511716694) true).map Grid.toRows)
private def box27773_12_gram86_right : Option (Grid 12) := box27773_12_gram86_rightRows.map Grid.ofRows
private theorem box27773_12_gram86_right_eq : splitChild? row27773Orientation.signs box27773_12_gram86_run0 0 0 1 2 (82764511716694) true = box27773_12_gram86_right := by decide +kernel

private def box27773_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram86_left.bind (run row27773Orientation.signs 32 0xb263b253b562635263b952b6b265b593b243b342b490b5a6b296b062b032a6214321b4a09650a4509640a065b2649253615260526042b032a2814251823152103210))).map Grid.toRows)
private def box27773_12_gram87_run0 : Option (Grid 12) := box27773_12_gram87_run0Rows.map Grid.ofRows
private theorem box27773_12_gram87_run0_eq : (box27773_12_gram86_left.bind (run row27773Orientation.signs 32 0xb263b253b562635263b952b6b265b593b243b342b490b5a6b296b062b032a6214321b4a09650a4509640a065b2649253615260526042b032a2814251823152103210)) = box27773_12_gram87_run0 := by decide +kernel

private def box27773_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram87_run0.bind (run row27773Orientation.signs 1 0xb263))).map Grid.toRows)
private def box27773_12_gram87_run32 : Option (Grid 12) := box27773_12_gram87_run32Rows.map Grid.ofRows
private theorem box27773_12_gram87_run32_eq : (box27773_12_gram87_run0.bind (run row27773Orientation.signs 1 0xb263)) = box27773_12_gram87_run32 := by decide +kernel

private theorem box27773_12_gram87_run : box27773_12_gram86_left.bind (run row27773Orientation.signs 33 0xb263b253b562635263b952b6b265b593b243b342b490b5a6b296b062b032a6214321b4a09650a4509640a065b2649253615260526042b032a2814251823152103210) = box27773_12_gram87_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0xb263b253b562635263b952b6b265b593b243b342b490b5a6b296b062b032a6214321b4a09650a4509640a065b2649253615260526042b032a2814251823152103210 box27773_12_gram87_run0_eq (box27773_12_gram87_run32_eq)

def box27773_12_gram87 : Tree 12 := .close 33 0xb263b253b562635263b952b6b265b593b243b342b490b5a6b296b062b032a6214321b4a09650a4509640a065b2649253615260526042b032a2814251823152103210
private theorem box27773_12_gram87_checked : box27773_12_gram87.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram87_run (by decide +kernel)

private def box27773_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram86_right.bind (run row27773Orientation.signs 32 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281a6217621a32163214321b4a096509640a420a265a065b7949754a083a3826352615260526042753281327132b032803282a1a28142518231a321732152103210))).map Grid.toRows)
private def box27773_12_gram88_run0 : Option (Grid 12) := box27773_12_gram88_run0Rows.map Grid.ofRows
private theorem box27773_12_gram88_run0_eq : (box27773_12_gram86_right.bind (run row27773Orientation.signs 32 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281a6217621a32163214321b4a096509640a420a265a065b7949754a083a3826352615260526042753281327132b032803282a1a28142518231a321732152103210)) = box27773_12_gram88_run0 := by decide +kernel

private def box27773_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram88_run0.bind (run row27773Orientation.signs 15 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281))).map Grid.toRows)
private def box27773_12_gram88_run32 : Option (Grid 12) := box27773_12_gram88_run32Rows.map Grid.ofRows
private theorem box27773_12_gram88_run32_eq : (box27773_12_gram88_run0.bind (run row27773Orientation.signs 15 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281)) = box27773_12_gram88_run32 := by decide +kernel

private theorem box27773_12_gram88_run : box27773_12_gram86_right.bind (run row27773Orientation.signs 47 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281a6217621a32163214321b4a096509640a420a265a065b7949754a083a3826352615260526042753281327132b032803282a1a28142518231a321732152103210) = box27773_12_gram88_run32 :=
  run_from_eq row27773Orientation.signs 32 15 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281a6217621a32163214321b4a096509640a420a265a065b7949754a083a3826352615260526042753281327132b032803282a1a28142518231a321732152103210 box27773_12_gram88_run0_eq (box27773_12_gram88_run32_eq)

def box27773_12_gram88 : Tree 12 := .close 47 0x51626152613252a063b9b3a6b376b7a5b593a083a382b342a73282a1a281a6217621a32163214321b4a096509640a420a265a065b7949754a083a3826352615260526042753281327132b032803282a1a28142518231a321732152103210
private theorem box27773_12_gram88_checked : box27773_12_gram88.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram88_run (by decide +kernel)

def box27773_12_gram86 : Tree 12 := .split 9 0x9053954090539540a2659053405153105210 1 2 (82764511716694) box27773_12_gram87 box27773_12_gram88
private theorem box27773_12_gram86_checked : box27773_12_gram86.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram86_run box27773_12_gram86_left_eq box27773_12_gram86_right_eq box27773_12_gram87_checked box27773_12_gram88_checked

private def box27773_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram85_right.bind (run row27773Orientation.signs 32 0xa495b4a09650964095407194a08397539053b0328032a78195409053a421a321602143509540a265a06571949754975390536152605275324251405153105210))).map Grid.toRows)
private def box27773_12_gram89_run0 : Option (Grid 12) := box27773_12_gram89_run0Rows.map Grid.ofRows
private theorem box27773_12_gram89_run0_eq : (box27773_12_gram85_right.bind (run row27773Orientation.signs 32 0xa495b4a09650964095407194a08397539053b0328032a78195409053a421a321602143509540a265a06571949754975390536152605275324251405153105210)) = box27773_12_gram89_run0 := by decide +kernel

private theorem box27773_12_gram89_run : box27773_12_gram85_right.bind (run row27773Orientation.signs 32 0xa495b4a09650964095407194a08397539053b0328032a78195409053a421a321602143509540a265a06571949754975390536152605275324251405153105210) = box27773_12_gram89_run0 :=
  box27773_12_gram89_run0_eq

private def box27773_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram89_run0 0 0 1 2 (82764511716694) false).map Grid.toRows)
private def box27773_12_gram89_left : Option (Grid 12) := box27773_12_gram89_leftRows.map Grid.ofRows
private theorem box27773_12_gram89_left_eq : splitChild? row27773Orientation.signs box27773_12_gram89_run0 0 0 1 2 (82764511716694) false = box27773_12_gram89_left := by decide +kernel

private def box27773_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram89_run0 0 0 1 2 (82764511716694) true).map Grid.toRows)
private def box27773_12_gram89_right : Option (Grid 12) := box27773_12_gram89_rightRows.map Grid.ofRows
private theorem box27773_12_gram89_right_eq : splitChild? row27773Orientation.signs box27773_12_gram89_run0 0 0 1 2 (82764511716694) true = box27773_12_gram89_right := by decide +kernel

private def box27773_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram89_left.bind (run row27773Orientation.signs 32 0x5162613263b9b3a6b376b7a5b593b342a721a6217621a32163214321b4a0964063b9b3a973a864a5a265a0657194a9749754a0839753615260527532b032a2714251a721a621a421a321602152103210))).map Grid.toRows)
private def box27773_12_gram90_run0 : Option (Grid 12) := box27773_12_gram90_run0Rows.map Grid.ofRows
private theorem box27773_12_gram90_run0_eq : (box27773_12_gram89_left.bind (run row27773Orientation.signs 32 0x5162613263b9b3a6b376b7a5b593b342a721a6217621a32163214321b4a0964063b9b3a973a864a5a265a0657194a9749754a0839753615260527532b032a2714251a721a621a421a321602152103210)) = box27773_12_gram90_run0 := by decide +kernel

private def box27773_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram90_run0.bind (run row27773Orientation.signs 8 0x5162613263b9b3a6b376b7a5b593b342))).map Grid.toRows)
private def box27773_12_gram90_run32 : Option (Grid 12) := box27773_12_gram90_run32Rows.map Grid.ofRows
private theorem box27773_12_gram90_run32_eq : (box27773_12_gram90_run0.bind (run row27773Orientation.signs 8 0x5162613263b9b3a6b376b7a5b593b342)) = box27773_12_gram90_run32 := by decide +kernel

private theorem box27773_12_gram90_run : box27773_12_gram89_left.bind (run row27773Orientation.signs 40 0x5162613263b9b3a6b376b7a5b593b342a721a6217621a32163214321b4a0964063b9b3a973a864a5a265a0657194a9749754a0839753615260527532b032a2714251a721a621a421a321602152103210) = box27773_12_gram90_run32 :=
  run_from_eq row27773Orientation.signs 32 8 0x5162613263b9b3a6b376b7a5b593b342a721a6217621a32163214321b4a0964063b9b3a973a864a5a265a0657194a9749754a0839753615260527532b032a2714251a721a621a421a321602152103210 box27773_12_gram90_run0_eq (box27773_12_gram90_run32_eq)

def box27773_12_gram90 : Tree 12 := .close 40 0x5162613263b9b3a6b376b7a5b593b342a721a6217621a32163214321b4a0964063b9b3a973a864a5a265a0657194a9749754a0839753615260527532b032a2714251a721a621a421a321602152103210
private theorem box27773_12_gram90_checked : box27773_12_gram90.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram90_run (by decide +kernel)

private def box27773_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram89_right.bind (run row27773Orientation.signs 21 0x1053536263b9b376b7a576a5b79475949754b59397536352b342a7327532425176217321632152103210))).map Grid.toRows)
private def box27773_12_gram91_run0 : Option (Grid 12) := box27773_12_gram91_run0Rows.map Grid.ofRows
private theorem box27773_12_gram91_run0_eq : (box27773_12_gram89_right.bind (run row27773Orientation.signs 21 0x1053536263b9b376b7a576a5b79475949754b59397536352b342a7327532425176217321632152103210)) = box27773_12_gram91_run0 := by decide +kernel

private theorem box27773_12_gram91_run : box27773_12_gram89_right.bind (run row27773Orientation.signs 21 0x1053536263b9b376b7a576a5b79475949754b59397536352b342a7327532425176217321632152103210) = box27773_12_gram91_run0 :=
  box27773_12_gram91_run0_eq

def box27773_12_gram91 : Tree 12 := .close 21 0x1053536263b9b376b7a576a5b79475949754b59397536352b342a7327532425176217321632152103210
private theorem box27773_12_gram91_checked : box27773_12_gram91.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram91_run (by decide +kernel)

def box27773_12_gram89 : Tree 12 := .split 32 0xa495b4a09650964095407194a08397539053b0328032a78195409053a421a321602143509540a265a06571949754975390536152605275324251405153105210 1 2 (82764511716694) box27773_12_gram90 box27773_12_gram91
private theorem box27773_12_gram89_checked : box27773_12_gram89.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram89_run box27773_12_gram89_left_eq box27773_12_gram89_right_eq box27773_12_gram90_checked box27773_12_gram91_checked

def box27773_12_gram85 : Tree 12 := .split 9 0xa621a2818271a26561528231732152103210 0 5 (130742704493633) box27773_12_gram86 box27773_12_gram89
private theorem box27773_12_gram85_checked : box27773_12_gram85.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram85_run box27773_12_gram85_left_eq box27773_12_gram85_right_eq box27773_12_gram86_checked box27773_12_gram89_checked

def box27773_12_gram77 : Tree 12 := .split 4 0xa295923191505210 1 2 (74739318826375) box27773_12_gram78 box27773_12_gram85
private theorem box27773_12_gram77_checked : box27773_12_gram77.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram77_run box27773_12_gram77_left_eq box27773_12_gram77_right_eq box27773_12_gram78_checked box27773_12_gram85_checked

private def box27773_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram76_right.bind (run row27773Orientation.signs 32 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_12_gram92_run0 : Option (Grid 12) := box27773_12_gram92_run0Rows.map Grid.ofRows
private theorem box27773_12_gram92_run0_eq : (box27773_12_gram76_right.bind (run row27773Orientation.signs 32 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310)) = box27773_12_gram92_run0 := by decide +kernel

private def box27773_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram92_run0.bind (run row27773Orientation.signs 32 0x5431539043909540905350439051405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341))).map Grid.toRows)
private def box27773_12_gram92_run32 : Option (Grid 12) := box27773_12_gram92_run32Rows.map Grid.ofRows
private theorem box27773_12_gram92_run32_eq : (box27773_12_gram92_run0.bind (run row27773Orientation.signs 32 0x5431539043909540905350439051405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341)) = box27773_12_gram92_run32 := by decide +kernel

private def box27773_12_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram92_run32.bind (run row27773Orientation.signs 2 0x54315390))).map Grid.toRows)
private def box27773_12_gram92_run64 : Option (Grid 12) := box27773_12_gram92_run64Rows.map Grid.ofRows
private theorem box27773_12_gram92_run64_eq : (box27773_12_gram92_run32.bind (run row27773Orientation.signs 2 0x54315390)) = box27773_12_gram92_run64 := by decide +kernel

private theorem box27773_12_gram92_run : box27773_12_gram76_right.bind (run row27773Orientation.signs 66 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310) = box27773_12_gram92_run64 :=
  run_from_eq row27773Orientation.signs 32 34 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310 box27773_12_gram92_run0_eq (run_from_eq row27773Orientation.signs 32 2 0x5431539043909540905350439051405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341 box27773_12_gram92_run32_eq (box27773_12_gram92_run64_eq))

def box27773_12_gram92 : Tree 12 := .close 66 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310
private theorem box27773_12_gram92_checked : box27773_12_gram92.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram92_run (by decide +kernel)

def box27773_12_gram76 : Tree 12 := .split 2 0x63203210 0 5 (141863825270063) box27773_12_gram77 box27773_12_gram92
theorem box27773_12_gram76_checked : box27773_12_gram76.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram76_run box27773_12_gram76_left_eq box27773_12_gram76_right_eq box27773_12_gram77_checked box27773_12_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
