module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram32_right.bind (run row27679Orientation.signs 3 0xb38490434031))).map Grid.toRows)
private def box27679_6_gram44_run0 : Option (Grid 12) := box27679_6_gram44_run0Rows.map Grid.ofRows
private theorem box27679_6_gram44_run0_eq : (box27679_6_gram32_right.bind (run row27679Orientation.signs 3 0xb38490434031)) = box27679_6_gram44_run0 := by decide +kernel

private theorem box27679_6_gram44_run : box27679_6_gram32_right.bind (run row27679Orientation.signs 3 0xb38490434031) = box27679_6_gram44_run0 :=
  box27679_6_gram44_run0_eq

private def box27679_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram44_run0 0 0 1 7 (-120399103452258) false).map Grid.toRows)
private def box27679_6_gram44_left : Option (Grid 12) := box27679_6_gram44_leftRows.map Grid.ofRows
private theorem box27679_6_gram44_left_eq : splitChild? row27679Orientation.signs box27679_6_gram44_run0 0 0 1 7 (-120399103452258) false = box27679_6_gram44_left := by decide +kernel

private def box27679_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram44_run0 0 0 1 7 (-120399103452258) true).map Grid.toRows)
private def box27679_6_gram44_right : Option (Grid 12) := box27679_6_gram44_rightRows.map Grid.ofRows
private theorem box27679_6_gram44_right_eq : splitChild? row27679Orientation.signs box27679_6_gram44_run0 0 0 1 7 (-120399103452258) true = box27679_6_gram44_right := by decide +kernel

private def box27679_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram44_left.bind (run row27679Orientation.signs 15 0x75bab5435471a82121303210b79397402130a38782713271734170417531))).map Grid.toRows)
private def box27679_6_gram45_run0 : Option (Grid 12) := box27679_6_gram45_run0Rows.map Grid.ofRows
private theorem box27679_6_gram45_run0_eq : (box27679_6_gram44_left.bind (run row27679Orientation.signs 15 0x75bab5435471a82121303210b79397402130a38782713271734170417531)) = box27679_6_gram45_run0 := by decide +kernel

private theorem box27679_6_gram45_run : box27679_6_gram44_left.bind (run row27679Orientation.signs 15 0x75bab5435471a82121303210b79397402130a38782713271734170417531) = box27679_6_gram45_run0 :=
  box27679_6_gram45_run0_eq

private def box27679_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram45_run0 0 0 3 4 (156024981942009) false).map Grid.toRows)
private def box27679_6_gram45_left : Option (Grid 12) := box27679_6_gram45_leftRows.map Grid.ofRows
private theorem box27679_6_gram45_left_eq : splitChild? row27679Orientation.signs box27679_6_gram45_run0 0 0 3 4 (156024981942009) false = box27679_6_gram45_left := by decide +kernel

private def box27679_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram45_run0 0 0 3 4 (156024981942009) true).map Grid.toRows)
private def box27679_6_gram45_right : Option (Grid 12) := box27679_6_gram45_rightRows.map Grid.ofRows
private theorem box27679_6_gram45_right_eq : splitChild? row27679Orientation.signs box27679_6_gram45_run0 0 0 3 4 (156024981942009) true = box27679_6_gram45_right := by decide +kernel

private def box27679_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram45_left.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b54354717541a34153415041543175bab5a785a7b7a5a475a175b5435471534175bab793b5435471974075bab084b0838073b5439043804354717541704154314031))).map Grid.toRows)
private def box27679_6_gram46_run0 : Option (Grid 12) := box27679_6_gram46_run0Rows.map Grid.ofRows
private theorem box27679_6_gram46_run0_eq : (box27679_6_gram45_left.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b54354717541a34153415041543175bab5a785a7b7a5a475a175b5435471534175bab793b5435471974075bab084b0838073b5439043804354717541704154314031)) = box27679_6_gram46_run0 := by decide +kernel

private def box27679_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram46_run0.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b543))).map Grid.toRows)
private def box27679_6_gram46_run32 : Option (Grid 12) := box27679_6_gram46_run32Rows.map Grid.ofRows
private theorem box27679_6_gram46_run32_eq : (box27679_6_gram46_run0.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b543)) = box27679_6_gram46_run32 := by decide +kernel

private def box27679_6_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram46_run32.bind (run row27679Orientation.signs 24 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a470))).map Grid.toRows)
private def box27679_6_gram46_run64 : Option (Grid 12) := box27679_6_gram46_run64Rows.map Grid.ofRows
private theorem box27679_6_gram46_run64_eq : (box27679_6_gram46_run32.bind (run row27679Orientation.signs 24 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a470)) = box27679_6_gram46_run64 := by decide +kernel

private theorem box27679_6_gram46_run : box27679_6_gram45_left.bind (run row27679Orientation.signs 88 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b54354717541a34153415041543175bab5a785a7b7a5a475a175b5435471534175bab793b5435471974075bab084b0838073b5439043804354717541704154314031) = box27679_6_gram46_run64 :=
  run_from_eq row27679Orientation.signs 32 56 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b54354717541a34153415041543175bab5a785a7b7a5a475a175b5435471534175bab793b5435471974075bab084b0838073b5439043804354717541704154314031 box27679_6_gram46_run0_eq (run_from_eq row27679Orientation.signs 32 24 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b543 box27679_6_gram46_run32_eq (box27679_6_gram46_run64_eq))

def box27679_6_gram46 : Tree 12 := .close 88 0xa0b4b0a4b084a054807354717351a4b0b490a47075baa0b9b084b054a054a973b543547175415431a4b0b790b490a47075baa3b8b5a7b3a7b7a5a375a854b054a054b793b083a073b5435471754153415431b490a47075baa3b8b5a785a7b3a7b7a5a375a854a354b054a054a073b54354717541a34153415041543175bab5a785a7b7a5a475a175b5435471534175bab793b5435471974075bab084b0838073b5439043804354717541704154314031
private theorem box27679_6_gram46_checked : box27679_6_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram46_run (by decide +kernel)

private def box27679_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram45_right.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7a475a175b0845073b54354715371b49075baa397b084b5435471b790b490974075baa387b084b793b08384738073b54390438043a07254717341704154314031))).map Grid.toRows)
private def box27679_6_gram47_run0 : Option (Grid 12) := box27679_6_gram47_run0Rows.map Grid.ofRows
private theorem box27679_6_gram47_run0_eq : (box27679_6_gram45_right.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7a475a175b0845073b54354715371b49075baa397b084b5435471b790b490974075baa387b084b793b08384738073b54390438043a07254717341704154314031)) = box27679_6_gram47_run0 := by decide +kernel

private def box27679_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram47_run0.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7))).map Grid.toRows)
private def box27679_6_gram47_run32 : Option (Grid 12) := box27679_6_gram47_run32Rows.map Grid.ofRows
private theorem box27679_6_gram47_run32_eq : (box27679_6_gram47_run0.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7)) = box27679_6_gram47_run32 := by decide +kernel

private def box27679_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram47_run32.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a7))).map Grid.toRows)
private def box27679_6_gram47_run64 : Option (Grid 12) := box27679_6_gram47_run64Rows.map Grid.ofRows
private theorem box27679_6_gram47_run64_eq : (box27679_6_gram47_run32.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a7)) = box27679_6_gram47_run64 := by decide +kernel

private def box27679_6_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram47_run64.bind (run row27679Orientation.signs 31 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854))).map Grid.toRows)
private def box27679_6_gram47_run96 : Option (Grid 12) := box27679_6_gram47_run96Rows.map Grid.ofRows
private theorem box27679_6_gram47_run96_eq : (box27679_6_gram47_run64.bind (run row27679Orientation.signs 31 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854)) = box27679_6_gram47_run96 := by decide +kernel

private theorem box27679_6_gram47_run : box27679_6_gram45_right.bind (run row27679Orientation.signs 127 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7a475a175b0845073b54354715371b49075baa397b084b5435471b790b490974075baa387b084b793b08384738073b54390438043a07254717341704154314031) = box27679_6_gram47_run96 :=
  run_from_eq row27679Orientation.signs 32 95 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7a475a175b0845073b54354715371b49075baa397b084b5435471b790b490974075baa387b084b793b08384738073b54390438043a07254717341704154314031 box27679_6_gram47_run0_eq (run_from_eq row27679Orientation.signs 32 63 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7 box27679_6_gram47_run32_eq (run_from_eq row27679Orientation.signs 32 31 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a7 box27679_6_gram47_run64_eq (box27679_6_gram47_run96_eq)))

def box27679_6_gram47 : Tree 12 := .close 127 0xa0b9b097b7a5b5a4b584b754a0547054b083a97350738453547153715431a9b0a4b0b490974085ba75baa0b9a3b8b5a7b3a7b7a5a475a375b584b084a854b054a0547054a973a0735073547153715431a4b0b790b49075baa3b8b5a785a7b7a5a475a375b584b084a854b054a054b7935471537150415431b49075bab5a785a7b3a7b7a5a475a375b084a854a354b054547153715431b490b54075bab5a785a7b7a5a475b084a85454715371b490b54075ba5471a0515041b54075ba85a7a475a175b0845073b54354715371b49075baa397b084b5435471b790b490974075baa387b084b793b08384738073b54390438043a07254717341704154314031
private theorem box27679_6_gram47_checked : box27679_6_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram47_run (by decide +kernel)

def box27679_6_gram45 : Tree 12 := .split 15 0x75bab5435471a82121303210b79397402130a38782713271734170417531 3 4 (156024981942009) box27679_6_gram46 box27679_6_gram47
private theorem box27679_6_gram45_checked : box27679_6_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram45_run box27679_6_gram45_left_eq box27679_6_gram45_right_eq box27679_6_gram46_checked box27679_6_gram47_checked

private theorem box27679_6_gram48_run : box27679_6_gram44_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram44_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram44_right

private def box27679_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram44_right 0 0 3 4 (156024981942009) false).map Grid.toRows)
private def box27679_6_gram48_left : Option (Grid 12) := box27679_6_gram48_leftRows.map Grid.ofRows
private theorem box27679_6_gram48_left_eq : splitChild? row27679Orientation.signs box27679_6_gram44_right 0 0 3 4 (156024981942009) false = box27679_6_gram48_left := by decide +kernel

private def box27679_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram44_right 0 0 3 4 (156024981942009) true).map Grid.toRows)
private def box27679_6_gram48_right : Option (Grid 12) := box27679_6_gram48_rightRows.map Grid.ofRows
private theorem box27679_6_gram48_right_eq : splitChild? row27679Orientation.signs box27679_6_gram44_right 0 0 3 4 (156024981942009) true = box27679_6_gram48_right := by decide +kernel

private def box27679_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram48_left.bind (run row27679Orientation.signs 6 0x914390438043754154314031))).map Grid.toRows)
private def box27679_6_gram49_run0 : Option (Grid 12) := box27679_6_gram49_run0Rows.map Grid.ofRows
private theorem box27679_6_gram49_run0_eq : (box27679_6_gram48_left.bind (run row27679Orientation.signs 6 0x914390438043754154314031)) = box27679_6_gram49_run0 := by decide +kernel

private theorem box27679_6_gram49_run : box27679_6_gram48_left.bind (run row27679Orientation.signs 6 0x914390438043754154314031) = box27679_6_gram49_run0 :=
  box27679_6_gram49_run0_eq

private def box27679_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram49_run0 0 0 1 7 (-110365603915630) false).map Grid.toRows)
private def box27679_6_gram49_left : Option (Grid 12) := box27679_6_gram49_leftRows.map Grid.ofRows
private theorem box27679_6_gram49_left_eq : splitChild? row27679Orientation.signs box27679_6_gram49_run0 0 0 1 7 (-110365603915630) false = box27679_6_gram49_left := by decide +kernel

private def box27679_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram49_run0 0 0 1 7 (-110365603915630) true).map Grid.toRows)
private def box27679_6_gram49_right : Option (Grid 12) := box27679_6_gram49_rightRows.map Grid.ofRows
private theorem box27679_6_gram49_right_eq : splitChild? row27679Orientation.signs box27679_6_gram49_run0 0 0 1 7 (-110365603915630) true = box27679_6_gram49_right := by decide +kernel

private def box27679_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram49_left.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341b54075ba54715041b54075bab084b54350435471b49075baa897a397b084b793b5435471b4909840974075bab084b793b0838073b54354719741754173417041))).map Grid.toRows)
private def box27679_6_gram50_run0 : Option (Grid 12) := box27679_6_gram50_run0Rows.map Grid.ofRows
private theorem box27679_6_gram50_run0_eq : (box27679_6_gram49_left.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341b54075ba54715041b54075bab084b54350435471b49075baa897a397b084b793b5435471b4909840974075bab084b793b0838073b54354719741754173417041)) = box27679_6_gram50_run0 := by decide +kernel

private def box27679_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram50_run0.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341))).map Grid.toRows)
private def box27679_6_gram50_run32 : Option (Grid 12) := box27679_6_gram50_run32Rows.map Grid.ofRows
private theorem box27679_6_gram50_run32_eq : (box27679_6_gram50_run0.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341)) = box27679_6_gram50_run32 := by decide +kernel

private def box27679_6_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram50_run32.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a47154717541))).map Grid.toRows)
private def box27679_6_gram50_run64 : Option (Grid 12) := box27679_6_gram50_run64Rows.map Grid.ofRows
private theorem box27679_6_gram50_run64_eq : (box27679_6_gram50_run32.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a47154717541)) = box27679_6_gram50_run64 := by decide +kernel

private def box27679_6_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram50_run64.bind (run row27679Orientation.signs 14 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a4715471))).map Grid.toRows)
private def box27679_6_gram50_run96 : Option (Grid 12) := box27679_6_gram50_run96Rows.map Grid.ofRows
private theorem box27679_6_gram50_run96_eq : (box27679_6_gram50_run64.bind (run row27679Orientation.signs 14 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a4715471)) = box27679_6_gram50_run96 := by decide +kernel

private theorem box27679_6_gram50_run : box27679_6_gram49_left.bind (run row27679Orientation.signs 110 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341b54075ba54715041b54075bab084b54350435471b49075baa897a397b084b793b5435471b4909840974075bab084b793b0838073b54354719741754173417041) = box27679_6_gram50_run96 :=
  run_from_eq row27679Orientation.signs 32 78 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341b54075ba54715041b54075bab084b54350435471b49075baa897a397b084b793b5435471b4909840974075bab084b793b0838073b54354719741754173417041 box27679_6_gram50_run0_eq (run_from_eq row27679Orientation.signs 32 46 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341 box27679_6_gram50_run32_eq (run_from_eq row27679Orientation.signs 32 14 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a47154717541 box27679_6_gram50_run64_eq (box27679_6_gram50_run96_eq)))

def box27679_6_gram50 : Tree 12 := .close 110 0x90baa0b9b0a7b7a5b084b054a054705475a3b793a073a971a47154715371b490b3a7a387a375a175a854b05475a3a173a4535471a3717541a34153415431a9b0a387a475a175a174a854b054a05475a3a973a073a453a4715471754153415431854075ba85a7a387a087a175a174a854a354a453a47154715341b540854075ba85a7a175a174a45354717541534150415431b54075baa38754715341b54075ba54715041b54075bab084b54350435471b49075baa897a397b084b793b5435471b4909840974075bab084b793b0838073b54354719741754173417041
private theorem box27679_6_gram50_checked : box27679_6_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram50_run (by decide +kernel)

private def box27679_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram49_right.bind (run row27679Orientation.signs 9 0xa387a897a397327098409740807373417041))).map Grid.toRows)
private def box27679_6_gram51_run0 : Option (Grid 12) := box27679_6_gram51_run0Rows.map Grid.ofRows
private theorem box27679_6_gram51_run0_eq : (box27679_6_gram49_right.bind (run row27679Orientation.signs 9 0xa387a897a397327098409740807373417041)) = box27679_6_gram51_run0 := by decide +kernel

private theorem box27679_6_gram51_run : box27679_6_gram49_right.bind (run row27679Orientation.signs 9 0xa387a897a397327098409740807373417041) = box27679_6_gram51_run0 :=
  box27679_6_gram51_run0_eq

private def box27679_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram51_run0 0 0 3 4 (150990086687506) false).map Grid.toRows)
private def box27679_6_gram51_left : Option (Grid 12) := box27679_6_gram51_leftRows.map Grid.ofRows
private theorem box27679_6_gram51_left_eq : splitChild? row27679Orientation.signs box27679_6_gram51_run0 0 0 3 4 (150990086687506) false = box27679_6_gram51_left := by decide +kernel

private def box27679_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram51_run0 0 0 3 4 (150990086687506) true).map Grid.toRows)
private def box27679_6_gram51_right : Option (Grid 12) := box27679_6_gram51_rightRows.map Grid.ofRows
private theorem box27679_6_gram51_right_eq : splitChild? row27679Orientation.signs box27679_6_gram51_run0 0 0 3 4 (150990086687506) true = box27679_6_gram51_right := by decide +kernel

private def box27679_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram51_left.bind (run row27679Orientation.signs 32 0x327575a3a352a3715371a341a387a1875296a895a475a17575a35273957185715471a9b0927085a7a397a097a387a087b08475a39741a821b490a387b084b083a97382738173217380737563984391439043804375417341704154314031))).map Grid.toRows)
private def box27679_6_gram52_run0 : Option (Grid 12) := box27679_6_gram52_run0Rows.map Grid.ofRows
private theorem box27679_6_gram52_run0_eq : (box27679_6_gram51_left.bind (run row27679Orientation.signs 32 0x327575a3a352a3715371a341a387a1875296a895a475a17575a35273957185715471a9b0927085a7a397a097a387a087b08475a39741a821b490a387b084b083a97382738173217380737563984391439043804375417341704154314031)) = box27679_6_gram52_run0 := by decide +kernel

private def box27679_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram52_run0.bind (run row27679Orientation.signs 15 0x327575a3a352a3715371a341a387a1875296a895a475a17575a352739571))).map Grid.toRows)
private def box27679_6_gram52_run32 : Option (Grid 12) := box27679_6_gram52_run32Rows.map Grid.ofRows
private theorem box27679_6_gram52_run32_eq : (box27679_6_gram52_run0.bind (run row27679Orientation.signs 15 0x327575a3a352a3715371a341a387a1875296a895a475a17575a352739571)) = box27679_6_gram52_run32 := by decide +kernel

private theorem box27679_6_gram52_run : box27679_6_gram51_left.bind (run row27679Orientation.signs 47 0x327575a3a352a3715371a341a387a1875296a895a475a17575a35273957185715471a9b0927085a7a397a097a387a087b08475a39741a821b490a387b084b083a97382738173217380737563984391439043804375417341704154314031) = box27679_6_gram52_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x327575a3a352a3715371a341a387a1875296a895a475a17575a35273957185715471a9b0927085a7a397a097a387a087b08475a39741a821b490a387b084b083a97382738173217380737563984391439043804375417341704154314031 box27679_6_gram52_run0_eq (box27679_6_gram52_run32_eq)

def box27679_6_gram52 : Tree 12 := .close 47 0x327575a3a352a3715371a341a387a1875296a895a475a17575a35273957185715471a9b0927085a7a397a097a387a087b08475a39741a821b490a387b084b083a97382738173217380737563984391439043804375417341704154314031
private theorem box27679_6_gram52_checked : box27679_6_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram52_run (by decide +kernel)

private def box27679_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram51_right.bind (run row27679Orientation.signs 32 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043763295718471547182719741b790b49092703270984097408430a897b08475a3b1938193b083a973817380737563984391439043804373417041403198408430))).map Grid.toRows)
private def box27679_6_gram53_run0 : Option (Grid 12) := box27679_6_gram53_run0Rows.map Grid.ofRows
private theorem box27679_6_gram53_run0_eq : (box27679_6_gram51_right.bind (run row27679Orientation.signs 32 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043763295718471547182719741b790b49092703270984097408430a897b08475a3b1938193b083a973817380737563984391439043804373417041403198408430)) = box27679_6_gram53_run0 := by decide +kernel

private def box27679_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram53_run0.bind (run row27679Orientation.signs 32 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043))).map Grid.toRows)
private def box27679_6_gram53_run32 : Option (Grid 12) := box27679_6_gram53_run32Rows.map Grid.ofRows
private theorem box27679_6_gram53_run32_eq : (box27679_6_gram53_run0.bind (run row27679Orientation.signs 32 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043)) = box27679_6_gram53_run32 := by decide +kernel

private def box27679_6_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram53_run32.bind (run row27679Orientation.signs 15 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187))).map Grid.toRows)
private def box27679_6_gram53_run64 : Option (Grid 12) := box27679_6_gram53_run64Rows.map Grid.ofRows
private theorem box27679_6_gram53_run64_eq : (box27679_6_gram53_run32.bind (run row27679Orientation.signs 15 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187)) = box27679_6_gram53_run64 := by decide +kernel

private theorem box27679_6_gram53_run : box27679_6_gram51_right.bind (run row27679Orientation.signs 79 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043763295718471547182719741b790b49092703270984097408430a897b08475a3b1938193b083a973817380737563984391439043804373417041403198408430) = box27679_6_gram53_run64 :=
  run_from_eq row27679Orientation.signs 32 47 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043763295718471547182719741b790b49092703270984097408430a897b08475a3b1938193b083a973817380737563984391439043804373417041403198408430 box27679_6_gram53_run0_eq (run_from_eq row27679Orientation.signs 32 15 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043 box27679_6_gram53_run32_eq (box27679_6_gram53_run64_eq))

def box27679_6_gram53 : Tree 12 := .close 79 0xb0a4b084a493a073a352b091a971a471a051a341a9b0b490b1a7a387a187a0875296b7a5a895a095a975a175b584b08475a37532a132957153418521a9b0b49075ba85a7a897a397a097a387a08775965296b084827352732173b5435043763295718471547182719741b790b49092703270984097408430a897b08475a3b1938193b083a973817380737563984391439043804373417041403198408430
private theorem box27679_6_gram53_checked : box27679_6_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram53_run (by decide +kernel)

def box27679_6_gram51 : Tree 12 := .split 9 0xa387a897a397327098409740807373417041 3 4 (150990086687506) box27679_6_gram52 box27679_6_gram53
private theorem box27679_6_gram51_checked : box27679_6_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram51_run box27679_6_gram51_left_eq box27679_6_gram51_right_eq box27679_6_gram52_checked box27679_6_gram53_checked

def box27679_6_gram49 : Tree 12 := .split 6 0x914390438043754154314031 1 7 (-110365603915630) box27679_6_gram50 box27679_6_gram51
private theorem box27679_6_gram49_checked : box27679_6_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram49_run box27679_6_gram49_left_eq box27679_6_gram49_right_eq box27679_6_gram50_checked box27679_6_gram51_checked

private def box27679_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram48_right.bind (run row27679Orientation.signs 12 0xb490b084b490b084b490b084b384b0839043804354314031))).map Grid.toRows)
private def box27679_6_gram54_run0 : Option (Grid 12) := box27679_6_gram54_run0Rows.map Grid.ofRows
private theorem box27679_6_gram54_run0_eq : (box27679_6_gram48_right.bind (run row27679Orientation.signs 12 0xb490b084b490b084b490b084b384b0839043804354314031)) = box27679_6_gram54_run0 := by decide +kernel

private theorem box27679_6_gram54_run : box27679_6_gram48_right.bind (run row27679Orientation.signs 12 0xb490b084b490b084b490b084b384b0839043804354314031) = box27679_6_gram54_run0 :=
  box27679_6_gram54_run0_eq

private def box27679_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram54_run0 0 0 1 7 (-110365603915630) false).map Grid.toRows)
private def box27679_6_gram54_left : Option (Grid 12) := box27679_6_gram54_leftRows.map Grid.ofRows
private theorem box27679_6_gram54_left_eq : splitChild? row27679Orientation.signs box27679_6_gram54_run0 0 0 1 7 (-110365603915630) false = box27679_6_gram54_left := by decide +kernel

private def box27679_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram54_run0 0 0 1 7 (-110365603915630) true).map Grid.toRows)
private def box27679_6_gram54_right : Option (Grid 12) := box27679_6_gram54_rightRows.map Grid.ofRows
private theorem box27679_6_gram54_right_eq : splitChild? row27679Orientation.signs box27679_6_gram54_run0 0 0 1 7 (-110365603915630) true = box27679_6_gram54_right := by decide +kernel

private def box27679_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram54_left.bind (run row27679Orientation.signs 19 0x547175bab543547175bab543547175bab543547175ba4297b5435471b7909270974070417531))).map Grid.toRows)
private def box27679_6_gram55_run0 : Option (Grid 12) := box27679_6_gram55_run0Rows.map Grid.ofRows
private theorem box27679_6_gram55_run0_eq : (box27679_6_gram54_left.bind (run row27679Orientation.signs 19 0x547175bab543547175bab543547175bab543547175ba4297b5435471b7909270974070417531)) = box27679_6_gram55_run0 := by decide +kernel

private theorem box27679_6_gram55_run : box27679_6_gram54_left.bind (run row27679Orientation.signs 19 0x547175bab543547175bab543547175bab543547175ba4297b5435471b7909270974070417531) = box27679_6_gram55_run0 :=
  box27679_6_gram55_run0_eq

private def box27679_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram55_run0 0 0 3 4 (161059877196512) false).map Grid.toRows)
private def box27679_6_gram55_left : Option (Grid 12) := box27679_6_gram55_leftRows.map Grid.ofRows
private theorem box27679_6_gram55_left_eq : splitChild? row27679Orientation.signs box27679_6_gram55_run0 0 0 3 4 (161059877196512) false = box27679_6_gram55_left := by decide +kernel

private def box27679_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram55_run0 0 0 3 4 (161059877196512) true).map Grid.toRows)
private def box27679_6_gram55_right : Option (Grid 12) := box27679_6_gram55_rightRows.map Grid.ofRows
private theorem box27679_6_gram55_right_eq : splitChild? row27679Orientation.signs box27679_6_gram55_run0 0 0 3 4 (161059877196512) true = box27679_6_gram55_right := by decide +kernel

private def box27679_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram55_left.bind (run row27679Orientation.signs 32 0x71bab7a5a1757532b19075ba5296b084527395717531b790b490927032709740b540843075bab084b19384738073b54391439043804332717341704150414031))).map Grid.toRows)
private def box27679_6_gram56_run0 : Option (Grid 12) := box27679_6_gram56_run0Rows.map Grid.ofRows
private theorem box27679_6_gram56_run0_eq : (box27679_6_gram55_left.bind (run row27679Orientation.signs 32 0x71bab7a5a1757532b19075ba5296b084527395717531b790b490927032709740b540843075bab084b19384738073b54391439043804332717341704150414031)) = box27679_6_gram56_run0 := by decide +kernel

private theorem box27679_6_gram56_run : box27679_6_gram55_left.bind (run row27679Orientation.signs 32 0x71bab7a5a1757532b19075ba5296b084527395717531b790b490927032709740b540843075bab084b19384738073b54391439043804332717341704150414031) = box27679_6_gram56_run0 :=
  box27679_6_gram56_run0_eq

def box27679_6_gram56 : Tree 12 := .close 32 0x71bab7a5a1757532b19075ba5296b084527395717531b790b490927032709740b540843075bab084b19384738073b54391439043804332717341704150414031
private theorem box27679_6_gram56_checked : box27679_6_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram56_run (by decide +kernel)

private def box27679_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram55_right.bind (run row27679Orientation.signs 32 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba75965296b584b08421745273763295718571547182719831b790b490927042703270974075bab084b793b193819384739843b5439143904380437341704154314031))).map Grid.toRows)
private def box27679_6_gram57_run0 : Option (Grid 12) := box27679_6_gram57_run0Rows.map Grid.ofRows
private theorem box27679_6_gram57_run0_eq : (box27679_6_gram55_right.bind (run row27679Orientation.signs 32 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba75965296b584b08421745273763295718571547182719831b790b490927042703270974075bab084b793b193819384739843b5439143904380437341704154314031)) = box27679_6_gram57_run0 := by decide +kernel

private def box27679_6_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram57_run0.bind (run row27679Orientation.signs 14 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba7596))).map Grid.toRows)
private def box27679_6_gram57_run32 : Option (Grid 12) := box27679_6_gram57_run32Rows.map Grid.ofRows
private theorem box27679_6_gram57_run32_eq : (box27679_6_gram57_run0.bind (run row27679Orientation.signs 14 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba7596)) = box27679_6_gram57_run32 := by decide +kernel

private theorem box27679_6_gram57_run : box27679_6_gram55_right.bind (run row27679Orientation.signs 46 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba75965296b584b08421745273763295718571547182719831b790b490927042703270974075bab084b793b193819384739843b5439143904380437341704154314031) = box27679_6_gram57_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba75965296b584b08421745273763295718571547182719831b790b490927042703270974075bab084b793b193819384739843b5439143904380437341704154314031 box27679_6_gram57_run0_eq (box27679_6_gram57_run32_eq)

def box27679_6_gram57 : Tree 12 := .close 46 0x81b991b8b1a7b7a5a175b5847532857154718521b790b49075ba75965296b584b08421745273763295718571547182719831b790b490927042703270974075bab084b793b193819384739843b5439143904380437341704154314031
private theorem box27679_6_gram57_checked : box27679_6_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram57_run (by decide +kernel)

def box27679_6_gram55 : Tree 12 := .split 19 0x547175bab543547175bab543547175bab543547175ba4297b5435471b7909270974070417531 3 4 (161059877196512) box27679_6_gram56 box27679_6_gram57
private theorem box27679_6_gram55_checked : box27679_6_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram55_run box27679_6_gram55_left_eq box27679_6_gram55_right_eq box27679_6_gram56_checked box27679_6_gram57_checked

private def box27679_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram54_right.bind (run row27679Orientation.signs 3 0xb79097407041))).map Grid.toRows)
private def box27679_6_gram58_run0 : Option (Grid 12) := box27679_6_gram58_run0Rows.map Grid.ofRows
private theorem box27679_6_gram58_run0_eq : (box27679_6_gram54_right.bind (run row27679Orientation.signs 3 0xb79097407041)) = box27679_6_gram58_run0 := by decide +kernel

private theorem box27679_6_gram58_run : box27679_6_gram54_right.bind (run row27679Orientation.signs 3 0xb79097407041) = box27679_6_gram58_run0 :=
  box27679_6_gram58_run0_eq

private def box27679_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram58_run0 0 0 3 4 (161059877196512) false).map Grid.toRows)
private def box27679_6_gram58_left : Option (Grid 12) := box27679_6_gram58_leftRows.map Grid.ofRows
private theorem box27679_6_gram58_left_eq : splitChild? row27679Orientation.signs box27679_6_gram58_run0 0 0 3 4 (161059877196512) false = box27679_6_gram58_left := by decide +kernel

private def box27679_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram58_run0 0 0 3 4 (161059877196512) true).map Grid.toRows)
private def box27679_6_gram58_right : Option (Grid 12) := box27679_6_gram58_rightRows.map Grid.ofRows
private theorem box27679_6_gram58_right_eq : splitChild? row27679Orientation.signs box27679_6_gram58_run0 0 0 3 4 (161059877196512) true = box27679_6_gram58_right := by decide +kernel

private def box27679_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram58_left.bind (run row27679Orientation.signs 32 0x71bab1a7b7a5a1757532b190b54075ba5296b084b5439571547175ba7563b54376325471b790b490927032709740843075bab084b1938073b54391439043804354717341704154314031))).map Grid.toRows)
private def box27679_6_gram59_run0 : Option (Grid 12) := box27679_6_gram59_run0Rows.map Grid.ofRows
private theorem box27679_6_gram59_run0_eq : (box27679_6_gram58_left.bind (run row27679Orientation.signs 32 0x71bab1a7b7a5a1757532b190b54075ba5296b084b5439571547175ba7563b54376325471b790b490927032709740843075bab084b1938073b54391439043804354717341704154314031)) = box27679_6_gram59_run0 := by decide +kernel

private def box27679_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram59_run0.bind (run row27679Orientation.signs 5 0x71bab1a7b7a5a1757532))).map Grid.toRows)
private def box27679_6_gram59_run32 : Option (Grid 12) := box27679_6_gram59_run32Rows.map Grid.ofRows
private theorem box27679_6_gram59_run32_eq : (box27679_6_gram59_run0.bind (run row27679Orientation.signs 5 0x71bab1a7b7a5a1757532)) = box27679_6_gram59_run32 := by decide +kernel

private theorem box27679_6_gram59_run : box27679_6_gram58_left.bind (run row27679Orientation.signs 37 0x71bab1a7b7a5a1757532b190b54075ba5296b084b5439571547175ba7563b54376325471b790b490927032709740843075bab084b1938073b54391439043804354717341704154314031) = box27679_6_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x71bab1a7b7a5a1757532b190b54075ba5296b084b5439571547175ba7563b54376325471b790b490927032709740843075bab084b1938073b54391439043804354717341704154314031 box27679_6_gram59_run0_eq (box27679_6_gram59_run32_eq)

def box27679_6_gram59 : Tree 12 := .close 37 0x71bab1a7b7a5a1757532b190b54075ba5296b084b5439571547175ba7563b54376325471b790b490927032709740843075bab084b1938073b54391439043804354717341704154314031
private theorem box27679_6_gram59_checked : box27679_6_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram59_run (by decide +kernel)

private def box27679_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram58_right.bind (run row27679Orientation.signs 32 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296b084b5439571547175baa8977563b5437632547197419831b790b49092703270974075bab084b793b193819384739843b5439143904380435471734170414031))).map Grid.toRows)
private def box27679_6_gram60_run0 : Option (Grid 12) := box27679_6_gram60_run0Rows.map Grid.ofRows
private theorem box27679_6_gram60_run0_eq : (box27679_6_gram58_right.bind (run row27679Orientation.signs 32 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296b084b5439571547175baa8977563b5437632547197419831b790b49092703270974075bab084b793b193819384739843b5439143904380435471734170414031)) = box27679_6_gram60_run0 := by decide +kernel

private def box27679_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram60_run0.bind (run row27679Orientation.signs 15 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296))).map Grid.toRows)
private def box27679_6_gram60_run32 : Option (Grid 12) := box27679_6_gram60_run32Rows.map Grid.ofRows
private theorem box27679_6_gram60_run32_eq : (box27679_6_gram60_run0.bind (run row27679Orientation.signs 15 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296)) = box27679_6_gram60_run32 := by decide +kernel

private theorem box27679_6_gram60_run : box27679_6_gram58_right.bind (run row27679Orientation.signs 47 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296b084b5439571547175baa8977563b5437632547197419831b790b49092703270974075bab084b793b193819384739843b5439143904380435471734170414031) = box27679_6_gram60_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296b084b5439571547175baa8977563b5437632547197419831b790b49092703270974075bab084b793b193819384739843b5439143904380435471734170414031 box27679_6_gram60_run0_eq (box27679_6_gram60_run32_eq)

def box27679_6_gram60 : Tree 12 := .close 47 0x71baa1b8b1a7b7a5a175b58475328571b790b490b19075ba85a775965296b084b5439571547175baa8977563b5437632547197419831b790b49092703270974075bab084b793b193819384739843b5439143904380435471734170414031
private theorem box27679_6_gram60_checked : box27679_6_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram60_run (by decide +kernel)

def box27679_6_gram58 : Tree 12 := .split 3 0xb79097407041 3 4 (161059877196512) box27679_6_gram59 box27679_6_gram60
private theorem box27679_6_gram58_checked : box27679_6_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram58_run box27679_6_gram58_left_eq box27679_6_gram58_right_eq box27679_6_gram59_checked box27679_6_gram60_checked

def box27679_6_gram54 : Tree 12 := .split 12 0xb490b084b490b084b490b084b384b0839043804354314031 1 7 (-110365603915630) box27679_6_gram55 box27679_6_gram58
private theorem box27679_6_gram54_checked : box27679_6_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram54_run box27679_6_gram54_left_eq box27679_6_gram54_right_eq box27679_6_gram55_checked box27679_6_gram58_checked

def box27679_6_gram48 : Tree 12 := .split 0 0x0 3 4 (156024981942009) box27679_6_gram49 box27679_6_gram54
private theorem box27679_6_gram48_checked : box27679_6_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram48_run box27679_6_gram48_left_eq box27679_6_gram48_right_eq box27679_6_gram49_checked box27679_6_gram54_checked

def box27679_6_gram44 : Tree 12 := .split 3 0xb38490434031 1 7 (-120399103452258) box27679_6_gram45 box27679_6_gram48
theorem box27679_6_gram44_checked : box27679_6_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram44_run box27679_6_gram44_left_eq box27679_6_gram44_right_eq box27679_6_gram45_checked box27679_6_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
