module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12313_15_start : Option (Grid 12) := box12313_15_startRows.map Grid.ofRows
private theorem box12313_15_start_eq : (some (angleStart row12313Pattern row12313Cuts (209329421742506, 209698857649439))) = box12313_15_start := by decide +kernel

private def box12313_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_start.bind (run row12313Orientation.signs 7 0x3210213032102130b9a8a386a054))).map Grid.toRows)
private def box12313_15_gram0_run0 : Option (Grid 12) := box12313_15_gram0_run0Rows.map Grid.ofRows
private theorem box12313_15_gram0_run0_eq : (box12313_15_start.bind (run row12313Orientation.signs 7 0x3210213032102130b9a8a386a054)) = box12313_15_gram0_run0 := by decide +kernel

private theorem box12313_15_gram0_run : box12313_15_start.bind (run row12313Orientation.signs 7 0x3210213032102130b9a8a386a054) = box12313_15_gram0_run0 :=
  box12313_15_gram0_run0_eq

private def box12313_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram0_run0 0 0 6 11 (-115344141586572) false).map Grid.toRows)
private def box12313_15_gram0_left : Option (Grid 12) := box12313_15_gram0_leftRows.map Grid.ofRows
private theorem box12313_15_gram0_left_eq : splitChild? row12313Orientation.signs box12313_15_gram0_run0 0 0 6 11 (-115344141586572) false = box12313_15_gram0_left := by decide +kernel

private def box12313_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram0_run0 0 0 6 11 (-115344141586572) true).map Grid.toRows)
private def box12313_15_gram0_right : Option (Grid 12) := box12313_15_gram0_rightRows.map Grid.ofRows
private theorem box12313_15_gram0_right_eq : splitChild? row12313Orientation.signs box12313_15_gram0_run0 0 0 6 11 (-115344141586572) true = box12313_15_gram0_right := by decide +kernel

private def box12313_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram0_left.bind (run row12313Orientation.signs 26 0x43652130321074b964b965b85397612063b7a7b686b2b6826082b9626032213032b8b286829564ba53b863b785b692b682b6b386))).map Grid.toRows)
private def box12313_15_gram1_run0 : Option (Grid 12) := box12313_15_gram1_run0Rows.map Grid.ofRows
private theorem box12313_15_gram1_run0_eq : (box12313_15_gram0_left.bind (run row12313Orientation.signs 26 0x43652130321074b964b965b85397612063b7a7b686b2b6826082b9626032213032b8b286829564ba53b863b785b692b682b6b386)) = box12313_15_gram1_run0 := by decide +kernel

private theorem box12313_15_gram1_run : box12313_15_gram0_left.bind (run row12313Orientation.signs 26 0x43652130321074b964b965b85397612063b7a7b686b2b6826082b9626032213032b8b286829564ba53b863b785b692b682b6b386) = box12313_15_gram1_run0 :=
  box12313_15_gram1_run0_eq

private def box12313_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram1_run0 0 0 9 11 (-76587619650107) false).map Grid.toRows)
private def box12313_15_gram1_left : Option (Grid 12) := box12313_15_gram1_leftRows.map Grid.ofRows
private theorem box12313_15_gram1_left_eq : splitChild? row12313Orientation.signs box12313_15_gram1_run0 0 0 9 11 (-76587619650107) false = box12313_15_gram1_left := by decide +kernel

private def box12313_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram1_run0 0 0 9 11 (-76587619650107) true).map Grid.toRows)
private def box12313_15_gram1_right : Option (Grid 12) := box12313_15_gram1_rightRows.map Grid.ofRows
private theorem box12313_15_gram1_right_eq : splitChild? row12313Orientation.signs box12313_15_gram1_run0 0 0 9 11 (-76587619650107) true = box12313_15_gram1_right := by decide +kernel

private def box12313_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram1_left.bind (run row12313Orientation.signs 17 0x43212130431032b843b7b4a674a64296829585924031431074b964b992b640313210))).map Grid.toRows)
private def box12313_15_gram2_run0 : Option (Grid 12) := box12313_15_gram2_run0Rows.map Grid.ofRows
private theorem box12313_15_gram2_run0_eq : (box12313_15_gram1_left.bind (run row12313Orientation.signs 17 0x43212130431032b843b7b4a674a64296829585924031431074b964b992b640313210)) = box12313_15_gram2_run0 := by decide +kernel

private theorem box12313_15_gram2_run : box12313_15_gram1_left.bind (run row12313Orientation.signs 17 0x43212130431032b843b7b4a674a64296829585924031431074b964b992b640313210) = box12313_15_gram2_run0 :=
  box12313_15_gram2_run0_eq

def box12313_15_gram2 : Tree 12 := .close 17 0x43212130431032b843b7b4a674a64296829585924031431074b964b992b640313210
private theorem box12313_15_gram2_checked : box12313_15_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram2_run (by decide +kernel)

private def box12313_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram1_right.bind (run row12313Orientation.signs 31 0x517451646154618386b281b261b2b1a26582b182b1625162a1425142b1326132213085b965b964b942b932b8b49774a64296b2868295b985928585b964b9))).map Grid.toRows)
private def box12313_15_gram3_run0 : Option (Grid 12) := box12313_15_gram3_run0Rows.map Grid.ofRows
private theorem box12313_15_gram3_run0_eq : (box12313_15_gram1_right.bind (run row12313Orientation.signs 31 0x517451646154618386b281b261b2b1a26582b182b1625162a1425142b1326132213085b965b964b942b932b8b49774a64296b2868295b985928585b964b9)) = box12313_15_gram3_run0 := by decide +kernel

private theorem box12313_15_gram3_run : box12313_15_gram1_right.bind (run row12313Orientation.signs 31 0x517451646154618386b281b261b2b1a26582b182b1625162a1425142b1326132213085b965b964b942b932b8b49774a64296b2868295b985928585b964b9) = box12313_15_gram3_run0 :=
  box12313_15_gram3_run0_eq

def box12313_15_gram3 : Tree 12 := .close 31 0x517451646154618386b281b261b2b1a26582b182b1625162a1425142b1326132213085b965b964b942b932b8b49774a64296b2868295b985928585b964b9
private theorem box12313_15_gram3_checked : box12313_15_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram3_run (by decide +kernel)

def box12313_15_gram1 : Tree 12 := .split 26 0x43652130321074b964b965b85397612063b7a7b686b2b6826082b9626032213032b8b286829564ba53b863b785b692b682b6b386 9 11 (-76587619650107) box12313_15_gram2 box12313_15_gram3
private theorem box12313_15_gram1_checked : box12313_15_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_15_gram1_run box12313_15_gram1_left_eq box12313_15_gram1_right_eq box12313_15_gram2_checked box12313_15_gram3_checked

private def box12313_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_15_gram4_run0 : Option (Grid 12) := box12313_15_gram4_run0Rows.map Grid.ofRows
private theorem box12313_15_gram4_run0_eq : (box12313_15_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_15_gram4_run0 := by decide +kernel

private theorem box12313_15_gram4_run : box12313_15_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_15_gram4_run0 :=
  box12313_15_gram4_run0_eq

private def box12313_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram4_run0 0 0 9 11 (-113967486704656) false).map Grid.toRows)
private def box12313_15_gram4_left : Option (Grid 12) := box12313_15_gram4_leftRows.map Grid.ofRows
private theorem box12313_15_gram4_left_eq : splitChild? row12313Orientation.signs box12313_15_gram4_run0 0 0 9 11 (-113967486704656) false = box12313_15_gram4_left := by decide +kernel

private def box12313_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram4_run0 0 0 9 11 (-113967486704656) true).map Grid.toRows)
private def box12313_15_gram4_right : Option (Grid 12) := box12313_15_gram4_rightRows.map Grid.ofRows
private theorem box12313_15_gram4_right_eq : splitChild? row12313Orientation.signs box12313_15_gram4_run0 0 0 9 11 (-113967486704656) true = box12313_15_gram4_right := by decide +kernel

private def box12313_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram4_left.bind (run row12313Orientation.signs 32 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b29597b492a32130321085b964b932a993b8a9b7a3b7b497b39797b4b9742130321032a9a3b7b49774a62130a7b974b964b932a993b8b398a9b7a3b7b39792b692b5))).map Grid.toRows)
private def box12313_15_gram5_run0 : Option (Grid 12) := box12313_15_gram5_run0Rows.map Grid.ofRows
private theorem box12313_15_gram5_run0_eq : (box12313_15_gram4_left.bind (run row12313Orientation.signs 32 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b29597b492a32130321085b964b932a993b8a9b7a3b7b497b39797b4b9742130321032a9a3b7b49774a62130a7b974b964b932a993b8b398a9b7a3b7b39792b692b5)) = box12313_15_gram5_run0 := by decide +kernel

private def box12313_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram5_run0.bind (run row12313Orientation.signs 32 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b295))).map Grid.toRows)
private def box12313_15_gram5_run32 : Option (Grid 12) := box12313_15_gram5_run32Rows.map Grid.ofRows
private theorem box12313_15_gram5_run32_eq : (box12313_15_gram5_run0.bind (run row12313Orientation.signs 32 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b295)) = box12313_15_gram5_run32 := by decide +kernel

private def box12313_15_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram5_run32.bind (run row12313Orientation.signs 32 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b8))).map Grid.toRows)
private def box12313_15_gram5_run64 : Option (Grid 12) := box12313_15_gram5_run64Rows.map Grid.ofRows
private theorem box12313_15_gram5_run64_eq : (box12313_15_gram5_run32.bind (run row12313Orientation.signs 32 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b8)) = box12313_15_gram5_run64 := by decide +kernel

private def box12313_15_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram5_run64.bind (run row12313Orientation.signs 30 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b8))).map Grid.toRows)
private def box12313_15_gram5_run96 : Option (Grid 12) := box12313_15_gram5_run96Rows.map Grid.ofRows
private theorem box12313_15_gram5_run96_eq : (box12313_15_gram5_run64.bind (run row12313Orientation.signs 30 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b8)) = box12313_15_gram5_run96 := by decide +kernel

private theorem box12313_15_gram5_run : box12313_15_gram4_left.bind (run row12313Orientation.signs 126 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b29597b492a32130321085b964b932a993b8a9b7a3b7b497b39797b4b9742130321032a9a3b7b49774a62130a7b974b964b932a993b8b398a9b7a3b7b39792b692b5) = box12313_15_gram5_run96 :=
  run_from_eq row12313Orientation.signs 32 94 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b29597b492a32130321085b964b932a993b8a9b7a3b7b497b39797b4b9742130321032a9a3b7b49774a62130a7b974b964b932a993b8b398a9b7a3b7b39792b692b5 box12313_15_gram5_run0_eq (run_from_eq row12313Orientation.signs 32 62 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b295 box12313_15_gram5_run32_eq (run_from_eq row12313Orientation.signs 32 30 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b8 box12313_15_gram5_run64_eq (box12313_15_gram5_run96_eq)))

def box12313_15_gram5 : Tree 12 := .close 126 0xa382a342823143213240423021304320321040b932b890b8b295b09590b4b094b97492a382a381b2b14250424031a32182a021304310321032a993b890b8a9b7a3b743b7b497b39774a6429642b5b2958295b09597b490b4a09492a382a3b183b073b1a2a142b042a0425042403121304310321085b964b932a993b890b8a9b743b7b497b397b197429642b5b295829597b4b974b054705492a381939083b0a2a042504240312130321032a9a9b743b7b497b39774a6429642b5b29597b492a32130321085b964b932a993b8a9b7a3b7b497b39797b4b9742130321032a9a3b7b49774a62130a7b974b964b932a993b8b398a9b7a3b7b39792b692b5
private theorem box12313_15_gram5_checked : box12313_15_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram5_run (by decide +kernel)

private theorem box12313_15_gram6_run : box12313_15_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_15_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_15_gram4_right

private def box12313_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram4_right 0 0 6 11 (-72610256770087) false).map Grid.toRows)
private def box12313_15_gram6_left : Option (Grid 12) := box12313_15_gram6_leftRows.map Grid.ofRows
private theorem box12313_15_gram6_left_eq : splitChild? row12313Orientation.signs box12313_15_gram4_right 0 0 6 11 (-72610256770087) false = box12313_15_gram6_left := by decide +kernel

private def box12313_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram4_right 0 0 6 11 (-72610256770087) true).map Grid.toRows)
private def box12313_15_gram6_right : Option (Grid 12) := box12313_15_gram6_rightRows.map Grid.ofRows
private theorem box12313_15_gram6_right_eq : splitChild? row12313Orientation.signs box12313_15_gram4_right 0 0 6 11 (-72610256770087) true = box12313_15_gram6_right := by decide +kernel

private def box12313_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram6_left.bind (run row12313Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12313_15_gram7_run0 : Option (Grid 12) := box12313_15_gram7_run0Rows.map Grid.ofRows
private theorem box12313_15_gram7_run0_eq : (box12313_15_gram6_left.bind (run row12313Orientation.signs 2 0x63b7b386)) = box12313_15_gram7_run0 := by decide +kernel

private theorem box12313_15_gram7_run : box12313_15_gram6_left.bind (run row12313Orientation.signs 2 0x63b7b386) = box12313_15_gram7_run0 :=
  box12313_15_gram7_run0_eq

private def box12313_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram7_run0 0 0 9 11 (-71921929329129) false).map Grid.toRows)
private def box12313_15_gram7_left : Option (Grid 12) := box12313_15_gram7_leftRows.map Grid.ofRows
private theorem box12313_15_gram7_left_eq : splitChild? row12313Orientation.signs box12313_15_gram7_run0 0 0 9 11 (-71921929329129) false = box12313_15_gram7_left := by decide +kernel

private def box12313_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram7_run0 0 0 9 11 (-71921929329129) true).map Grid.toRows)
private def box12313_15_gram7_right : Option (Grid 12) := box12313_15_gram7_rightRows.map Grid.ofRows
private theorem box12313_15_gram7_right_eq : splitChild? row12313Orientation.signs box12313_15_gram7_run0 0 0 9 11 (-71921929329129) true = box12313_15_gram7_right := by decide +kernel

private def box12313_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram7_left.bind (run row12313Orientation.signs 3 0x829585b992b6))).map Grid.toRows)
private def box12313_15_gram8_run0 : Option (Grid 12) := box12313_15_gram8_run0Rows.map Grid.ofRows
private theorem box12313_15_gram8_run0_eq : (box12313_15_gram7_left.bind (run row12313Orientation.signs 3 0x829585b992b6)) = box12313_15_gram8_run0 := by decide +kernel

private theorem box12313_15_gram8_run : box12313_15_gram7_left.bind (run row12313Orientation.signs 3 0x829585b992b6) = box12313_15_gram8_run0 :=
  box12313_15_gram8_run0_eq

private def box12313_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram8_run0 0 0 6 11 (-93977199178330) false).map Grid.toRows)
private def box12313_15_gram8_left : Option (Grid 12) := box12313_15_gram8_leftRows.map Grid.ofRows
private theorem box12313_15_gram8_left_eq : splitChild? row12313Orientation.signs box12313_15_gram8_run0 0 0 6 11 (-93977199178330) false = box12313_15_gram8_left := by decide +kernel

private def box12313_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram8_run0 0 0 6 11 (-93977199178330) true).map Grid.toRows)
private def box12313_15_gram8_right : Option (Grid 12) := box12313_15_gram8_rightRows.map Grid.ofRows
private theorem box12313_15_gram8_right_eq : splitChild? row12313Orientation.signs box12313_15_gram8_run0 0 0 6 11 (-93977199178330) true = box12313_15_gram8_right := by decide +kernel

private def box12313_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram8_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386))).map Grid.toRows)
private def box12313_15_gram9_run0 : Option (Grid 12) := box12313_15_gram9_run0Rows.map Grid.ofRows
private theorem box12313_15_gram9_run0_eq : (box12313_15_gram8_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386)) = box12313_15_gram9_run0 := by decide +kernel

private theorem box12313_15_gram9_run : box12313_15_gram8_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386) = box12313_15_gram9_run0 :=
  box12313_15_gram9_run0_eq

private def box12313_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram9_run0 0 0 9 11 (-92944708016893) false).map Grid.toRows)
private def box12313_15_gram9_left : Option (Grid 12) := box12313_15_gram9_leftRows.map Grid.ofRows
private theorem box12313_15_gram9_left_eq : splitChild? row12313Orientation.signs box12313_15_gram9_run0 0 0 9 11 (-92944708016893) false = box12313_15_gram9_left := by decide +kernel

private def box12313_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram9_run0 0 0 9 11 (-92944708016893) true).map Grid.toRows)
private def box12313_15_gram9_right : Option (Grid 12) := box12313_15_gram9_rightRows.map Grid.ofRows
private theorem box12313_15_gram9_right_eq : splitChild? row12313Orientation.signs box12313_15_gram9_run0 0 0 9 11 (-92944708016893) true = box12313_15_gram9_right := by decide +kernel

private def box12313_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram9_left.bind (run row12313Orientation.signs 32 0xb176b1a461a4b174b142a1427142a132613242717241324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6))).map Grid.toRows)
private def box12313_15_gram10_run0 : Option (Grid 12) := box12313_15_gram10_run0Rows.map Grid.ofRows
private theorem box12313_15_gram10_run0_eq : (box12313_15_gram9_left.bind (run row12313Orientation.signs 32 0xb176b1a461a4b174b142a1427142a132613242717241324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6)) = box12313_15_gram10_run0 := by decide +kernel

private def box12313_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram10_run0.bind (run row12313Orientation.signs 2 0xb176b1a4))).map Grid.toRows)
private def box12313_15_gram10_run32 : Option (Grid 12) := box12313_15_gram10_run32Rows.map Grid.ofRows
private theorem box12313_15_gram10_run32_eq : (box12313_15_gram10_run0.bind (run row12313Orientation.signs 2 0xb176b1a4)) = box12313_15_gram10_run32 := by decide +kernel

private theorem box12313_15_gram10_run : box12313_15_gram9_left.bind (run row12313Orientation.signs 34 0xb176b1a461a4b174b142a1427142a132613242717241324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6) = box12313_15_gram10_run32 :=
  run_from_eq row12313Orientation.signs 32 2 0xb176b1a461a4b174b142a1427142a132613242717241324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6 box12313_15_gram10_run0_eq (box12313_15_gram10_run32_eq)

def box12313_15_gram10 : Tree 12 := .close 34 0xb176b1a461a4b174b142a1427142a132613242717241324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6
private theorem box12313_15_gram10_checked : box12313_15_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram10_run (by decide +kernel)

private def box12313_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram9_right.bind (run row12313Orientation.signs 5 0x3210213032b8829585b9))).map Grid.toRows)
private def box12313_15_gram11_run0 : Option (Grid 12) := box12313_15_gram11_run0Rows.map Grid.ofRows
private theorem box12313_15_gram11_run0_eq : (box12313_15_gram9_right.bind (run row12313Orientation.signs 5 0x3210213032b8829585b9)) = box12313_15_gram11_run0 := by decide +kernel

private theorem box12313_15_gram11_run : box12313_15_gram9_right.bind (run row12313Orientation.signs 5 0x3210213032b8829585b9) = box12313_15_gram11_run0 :=
  box12313_15_gram11_run0_eq

private def box12313_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram11_run0 0 0 6 11 (-104660670382451) false).map Grid.toRows)
private def box12313_15_gram11_left : Option (Grid 12) := box12313_15_gram11_leftRows.map Grid.ofRows
private theorem box12313_15_gram11_left_eq : splitChild? row12313Orientation.signs box12313_15_gram11_run0 0 0 6 11 (-104660670382451) false = box12313_15_gram11_left := by decide +kernel

private def box12313_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram11_run0 0 0 6 11 (-104660670382451) true).map Grid.toRows)
private def box12313_15_gram11_right : Option (Grid 12) := box12313_15_gram11_rightRows.map Grid.ofRows
private theorem box12313_15_gram11_right_eq : splitChild? row12313Orientation.signs box12313_15_gram11_run0 0 0 6 11 (-104660670382451) true = box12313_15_gram11_right := by decide +kernel

private def box12313_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram11_left.bind (run row12313Orientation.signs 19 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386))).map Grid.toRows)
private def box12313_15_gram12_run0 : Option (Grid 12) := box12313_15_gram12_run0Rows.map Grid.ofRows
private theorem box12313_15_gram12_run0_eq : (box12313_15_gram11_left.bind (run row12313Orientation.signs 19 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386)) = box12313_15_gram12_run0 := by decide +kernel

private theorem box12313_15_gram12_run : box12313_15_gram11_left.bind (run row12313Orientation.signs 19 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386) = box12313_15_gram12_run0 :=
  box12313_15_gram12_run0_eq

def box12313_15_gram12 : Tree 12 := .close 19 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386
private theorem box12313_15_gram12_checked : box12313_15_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram12_run (by decide +kernel)

private def box12313_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram11_right.bind (run row12313Orientation.signs 3 0xa3b7a7b672b6))).map Grid.toRows)
private def box12313_15_gram13_run0 : Option (Grid 12) := box12313_15_gram13_run0Rows.map Grid.ofRows
private theorem box12313_15_gram13_run0_eq : (box12313_15_gram11_right.bind (run row12313Orientation.signs 3 0xa3b7a7b672b6)) = box12313_15_gram13_run0 := by decide +kernel

private theorem box12313_15_gram13_run : box12313_15_gram11_right.bind (run row12313Orientation.signs 3 0xa3b7a7b672b6) = box12313_15_gram13_run0 :=
  box12313_15_gram13_run0_eq

private def box12313_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram13_run0 0 0 9 11 (-82433318673011) false).map Grid.toRows)
private def box12313_15_gram13_left : Option (Grid 12) := box12313_15_gram13_leftRows.map Grid.ofRows
private theorem box12313_15_gram13_left_eq : splitChild? row12313Orientation.signs box12313_15_gram13_run0 0 0 9 11 (-82433318673011) false = box12313_15_gram13_left := by decide +kernel

private def box12313_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram13_run0 0 0 9 11 (-82433318673011) true).map Grid.toRows)
private def box12313_15_gram13_right : Option (Grid 12) := box12313_15_gram13_rightRows.map Grid.ofRows
private theorem box12313_15_gram13_right_eq : splitChild? row12313Orientation.signs box12313_15_gram13_run0 0 0 9 11 (-82433318673011) true = box12313_15_gram13_right := by decide +kernel

private def box12313_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram13_left.bind (run row12313Orientation.signs 32 0x41b7b1a7b176b1a461a4719491b2b4a2b1a26172a1427142a132427174212130321032b872b674a64296b295829561a4a132213085b974b964b972a932b8b197a9b6a2b692b6b295))).map Grid.toRows)
private def box12313_15_gram14_run0 : Option (Grid 12) := box12313_15_gram14_run0Rows.map Grid.ofRows
private theorem box12313_15_gram14_run0_eq : (box12313_15_gram13_left.bind (run row12313Orientation.signs 32 0x41b7b1a7b176b1a461a4719491b2b4a2b1a26172a1427142a132427174212130321032b872b674a64296b295829561a4a132213085b974b964b972a932b8b197a9b6a2b692b6b295)) = box12313_15_gram14_run0 := by decide +kernel

private def box12313_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram14_run0.bind (run row12313Orientation.signs 4 0x41b7b1a7b176b1a4))).map Grid.toRows)
private def box12313_15_gram14_run32 : Option (Grid 12) := box12313_15_gram14_run32Rows.map Grid.ofRows
private theorem box12313_15_gram14_run32_eq : (box12313_15_gram14_run0.bind (run row12313Orientation.signs 4 0x41b7b1a7b176b1a4)) = box12313_15_gram14_run32 := by decide +kernel

private theorem box12313_15_gram14_run : box12313_15_gram13_left.bind (run row12313Orientation.signs 36 0x41b7b1a7b176b1a461a4719491b2b4a2b1a26172a1427142a132427174212130321032b872b674a64296b295829561a4a132213085b974b964b972a932b8b197a9b6a2b692b6b295) = box12313_15_gram14_run32 :=
  run_from_eq row12313Orientation.signs 32 4 0x41b7b1a7b176b1a461a4719491b2b4a2b1a26172a1427142a132427174212130321032b872b674a64296b295829561a4a132213085b974b964b972a932b8b197a9b6a2b692b6b295 box12313_15_gram14_run0_eq (box12313_15_gram14_run32_eq)

def box12313_15_gram14 : Tree 12 := .close 36 0x41b7b1a7b176b1a461a4719491b2b4a2b1a26172a1427142a132427174212130321032b872b674a64296b295829561a4a132213085b974b964b972a932b8b197a9b6a2b692b6b295
private theorem box12313_15_gram14_checked : box12313_15_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram14_run (by decide +kernel)

private def box12313_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram13_right.bind (run row12313Orientation.signs 29 0xb197b1959175519491747183b1a281a2a1425142a132213087b932b8a8b687a674a64296b386a2768295729586b985b975b974b964b9b19797b6))).map Grid.toRows)
private def box12313_15_gram15_run0 : Option (Grid 12) := box12313_15_gram15_run0Rows.map Grid.ofRows
private theorem box12313_15_gram15_run0_eq : (box12313_15_gram13_right.bind (run row12313Orientation.signs 29 0xb197b1959175519491747183b1a281a2a1425142a132213087b932b8a8b687a674a64296b386a2768295729586b985b975b974b964b9b19797b6)) = box12313_15_gram15_run0 := by decide +kernel

private theorem box12313_15_gram15_run : box12313_15_gram13_right.bind (run row12313Orientation.signs 29 0xb197b1959175519491747183b1a281a2a1425142a132213087b932b8a8b687a674a64296b386a2768295729586b985b975b974b964b9b19797b6) = box12313_15_gram15_run0 :=
  box12313_15_gram15_run0_eq

def box12313_15_gram15 : Tree 12 := .close 29 0xb197b1959175519491747183b1a281a2a1425142a132213087b932b8a8b687a674a64296b386a2768295729586b985b975b974b964b9b19797b6
private theorem box12313_15_gram15_checked : box12313_15_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram15_run (by decide +kernel)

def box12313_15_gram13 : Tree 12 := .split 3 0xa3b7a7b672b6 9 11 (-82433318673011) box12313_15_gram14 box12313_15_gram15
private theorem box12313_15_gram13_checked : box12313_15_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram13_run box12313_15_gram13_left_eq box12313_15_gram13_right_eq box12313_15_gram14_checked box12313_15_gram15_checked

def box12313_15_gram11 : Tree 12 := .split 5 0x3210213032b8829585b9 6 11 (-104660670382451) box12313_15_gram12 box12313_15_gram13
private theorem box12313_15_gram11_checked : box12313_15_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram11_run box12313_15_gram11_left_eq box12313_15_gram11_right_eq box12313_15_gram12_checked box12313_15_gram13_checked

def box12313_15_gram9 : Tree 12 := .split 7 0xb295a3b763b7a7b692b682b6b386 9 11 (-92944708016893) box12313_15_gram10 box12313_15_gram11
private theorem box12313_15_gram9_checked : box12313_15_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_15_gram9_run box12313_15_gram9_left_eq box12313_15_gram9_right_eq box12313_15_gram10_checked box12313_15_gram11_checked

private def box12313_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram8_right.bind (run row12313Orientation.signs 2 0xa7b682b6))).map Grid.toRows)
private def box12313_15_gram16_run0 : Option (Grid 12) := box12313_15_gram16_run0Rows.map Grid.ofRows
private theorem box12313_15_gram16_run0_eq : (box12313_15_gram8_right.bind (run row12313Orientation.signs 2 0xa7b682b6)) = box12313_15_gram16_run0 := by decide +kernel

private theorem box12313_15_gram16_run : box12313_15_gram8_right.bind (run row12313Orientation.signs 2 0xa7b682b6) = box12313_15_gram16_run0 :=
  box12313_15_gram16_run0_eq

private def box12313_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram16_run0 0 0 9 11 (-92944708016893) false).map Grid.toRows)
private def box12313_15_gram16_left : Option (Grid 12) := box12313_15_gram16_leftRows.map Grid.ofRows
private theorem box12313_15_gram16_left_eq : splitChild? row12313Orientation.signs box12313_15_gram16_run0 0 0 9 11 (-92944708016893) false = box12313_15_gram16_left := by decide +kernel

private def box12313_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram16_run0 0 0 9 11 (-92944708016893) true).map Grid.toRows)
private def box12313_15_gram16_right : Option (Grid 12) := box12313_15_gram16_rightRows.map Grid.ofRows
private theorem box12313_15_gram16_right_eq : splitChild? row12313Orientation.signs box12313_15_gram16_run0 0 0 9 11 (-92944708016893) true = box12313_15_gram16_right := by decide +kernel

private def box12313_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram16_left.bind (run row12313Orientation.signs 14 0x21303210213032b8b49774a64296b295829585b974b964b9b39792b6))).map Grid.toRows)
private def box12313_15_gram17_run0 : Option (Grid 12) := box12313_15_gram17_run0Rows.map Grid.ofRows
private theorem box12313_15_gram17_run0_eq : (box12313_15_gram16_left.bind (run row12313Orientation.signs 14 0x21303210213032b8b49774a64296b295829585b974b964b9b39792b6)) = box12313_15_gram17_run0 := by decide +kernel

private theorem box12313_15_gram17_run : box12313_15_gram16_left.bind (run row12313Orientation.signs 14 0x21303210213032b8b49774a64296b295829585b974b964b9b39792b6) = box12313_15_gram17_run0 :=
  box12313_15_gram17_run0_eq

private def box12313_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram17_run0 0 0 6 11 (-83293727974209) false).map Grid.toRows)
private def box12313_15_gram17_left : Option (Grid 12) := box12313_15_gram17_leftRows.map Grid.ofRows
private theorem box12313_15_gram17_left_eq : splitChild? row12313Orientation.signs box12313_15_gram17_run0 0 0 6 11 (-83293727974209) false = box12313_15_gram17_left := by decide +kernel

private def box12313_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram17_run0 0 0 6 11 (-83293727974209) true).map Grid.toRows)
private def box12313_15_gram17_right : Option (Grid 12) := box12313_15_gram17_rightRows.map Grid.ofRows
private theorem box12313_15_gram17_right_eq : splitChild? row12313Orientation.signs box12313_15_gram17_run0 0 0 6 11 (-83293727974209) true = box12313_15_gram17_right := by decide +kernel

private def box12313_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram17_left.bind (run row12313Orientation.signs 32 0xa8323241a3212130321032a8a3b743b7a8b2b4a2b3a2a1427421a3212130321032a8a276a8b2a14242712130321032b8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b63210))).map Grid.toRows)
private def box12313_15_gram18_run0 : Option (Grid 12) := box12313_15_gram18_run0Rows.map Grid.ofRows
private theorem box12313_15_gram18_run0_eq : (box12313_15_gram17_left.bind (run row12313Orientation.signs 32 0xa8323241a3212130321032a8a3b743b7a8b2b4a2b3a2a1427421a3212130321032a8a276a8b2a14242712130321032b8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b63210)) = box12313_15_gram18_run0 := by decide +kernel

private def box12313_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram18_run0.bind (run row12313Orientation.signs 7 0xa8323241a3212130321032a8a3b7))).map Grid.toRows)
private def box12313_15_gram18_run32 : Option (Grid 12) := box12313_15_gram18_run32Rows.map Grid.ofRows
private theorem box12313_15_gram18_run32_eq : (box12313_15_gram18_run0.bind (run row12313Orientation.signs 7 0xa8323241a3212130321032a8a3b7)) = box12313_15_gram18_run32 := by decide +kernel

private theorem box12313_15_gram18_run : box12313_15_gram17_left.bind (run row12313Orientation.signs 39 0xa8323241a3212130321032a8a3b743b7a8b2b4a2b3a2a1427421a3212130321032a8a276a8b2a14242712130321032b8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b63210) = box12313_15_gram18_run32 :=
  run_from_eq row12313Orientation.signs 32 7 0xa8323241a3212130321032a8a3b743b7a8b2b4a2b3a2a1427421a3212130321032a8a276a8b2a14242712130321032b8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b63210 box12313_15_gram18_run0_eq (box12313_15_gram18_run32_eq)

def box12313_15_gram18 : Tree 12 := .close 39 0xa8323241a3212130321032a8a3b743b7a8b2b4a2b3a2a1427421a3212130321032a8a276a8b2a14242712130321032b8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b63210
private theorem box12313_15_gram18_checked : box12313_15_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram18_run (by decide +kernel)

private def box12313_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram17_right.bind (run row12313Orientation.signs 32 0x217371a2a14242a17261213032a8a1b7b17661a4719491b261b2b1a261a2b182a142a132a3212130321032a8a27682a3b18381a2a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210))).map Grid.toRows)
private def box12313_15_gram19_run0 : Option (Grid 12) := box12313_15_gram19_run0Rows.map Grid.ofRows
private theorem box12313_15_gram19_run0_eq : (box12313_15_gram17_right.bind (run row12313Orientation.signs 32 0x217371a2a14242a17261213032a8a1b7b17661a4719491b261b2b1a261a2b182a142a132a3212130321032a8a27682a3b18381a2a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210)) = box12313_15_gram19_run0 := by decide +kernel

private def box12313_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram19_run0.bind (run row12313Orientation.signs 8 0x217371a2a14242a17261213032a8a1b7))).map Grid.toRows)
private def box12313_15_gram19_run32 : Option (Grid 12) := box12313_15_gram19_run32Rows.map Grid.ofRows
private theorem box12313_15_gram19_run32_eq : (box12313_15_gram19_run0.bind (run row12313Orientation.signs 8 0x217371a2a14242a17261213032a8a1b7)) = box12313_15_gram19_run32 := by decide +kernel

private theorem box12313_15_gram19_run : box12313_15_gram17_right.bind (run row12313Orientation.signs 40 0x217371a2a14242a17261213032a8a1b7b17661a4719491b261b2b1a261a2b182a142a132a3212130321032a8a27682a3b18381a2a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210) = box12313_15_gram19_run32 :=
  run_from_eq row12313Orientation.signs 32 8 0x217371a2a14242a17261213032a8a1b7b17661a4719491b261b2b1a261a2b182a142a132a3212130321032a8a27682a3b18381a2a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210 box12313_15_gram19_run0_eq (box12313_15_gram19_run32_eq)

def box12313_15_gram19 : Tree 12 := .close 40 0x217371a2a14242a17261213032a8a1b7b17661a4719491b261b2b1a261a2b182a142a132a3212130321032a8a27682a3b18381a2a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210
private theorem box12313_15_gram19_checked : box12313_15_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram19_run (by decide +kernel)

def box12313_15_gram17 : Tree 12 := .split 14 0x21303210213032b8b49774a64296b295829585b974b964b9b39792b6 6 11 (-83293727974209) box12313_15_gram18 box12313_15_gram19
private theorem box12313_15_gram17_checked : box12313_15_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_15_gram17_run box12313_15_gram17_left_eq box12313_15_gram17_right_eq box12313_15_gram18_checked box12313_15_gram19_checked

private def box12313_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram16_right.bind (run row12313Orientation.signs 6 0x87a674a6829586b985b964b9))).map Grid.toRows)
private def box12313_15_gram20_run0 : Option (Grid 12) := box12313_15_gram20_run0Rows.map Grid.ofRows
private theorem box12313_15_gram20_run0_eq : (box12313_15_gram16_right.bind (run row12313Orientation.signs 6 0x87a674a6829586b985b964b9)) = box12313_15_gram20_run0 := by decide +kernel

private theorem box12313_15_gram20_run : box12313_15_gram16_right.bind (run row12313Orientation.signs 6 0x87a674a6829586b985b964b9) = box12313_15_gram20_run0 :=
  box12313_15_gram20_run0_eq

private def box12313_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram20_run0 0 0 6 11 (-83293727974209) false).map Grid.toRows)
private def box12313_15_gram20_left : Option (Grid 12) := box12313_15_gram20_leftRows.map Grid.ofRows
private theorem box12313_15_gram20_left_eq : splitChild? row12313Orientation.signs box12313_15_gram20_run0 0 0 6 11 (-83293727974209) false = box12313_15_gram20_left := by decide +kernel

private def box12313_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram20_run0 0 0 6 11 (-83293727974209) true).map Grid.toRows)
private def box12313_15_gram20_right : Option (Grid 12) := box12313_15_gram20_rightRows.map Grid.ofRows
private theorem box12313_15_gram20_right_eq : splitChild? row12313Orientation.signs box12313_15_gram20_run0 0 0 6 11 (-83293727974209) true = box12313_15_gram20_right := by decide +kernel

private def box12313_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram20_left.bind (run row12313Orientation.signs 14 0x321021303210213032a8a8b686b9a9b7a3b763b7a7b697b692b6b386))).map Grid.toRows)
private def box12313_15_gram21_run0 : Option (Grid 12) := box12313_15_gram21_run0Rows.map Grid.ofRows
private theorem box12313_15_gram21_run0_eq : (box12313_15_gram20_left.bind (run row12313Orientation.signs 14 0x321021303210213032a8a8b686b9a9b7a3b763b7a7b697b692b6b386)) = box12313_15_gram21_run0 := by decide +kernel

private theorem box12313_15_gram21_run : box12313_15_gram20_left.bind (run row12313Orientation.signs 14 0x321021303210213032a8a8b686b9a9b7a3b763b7a7b697b692b6b386) = box12313_15_gram21_run0 :=
  box12313_15_gram21_run0_eq

private def box12313_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram21_run0 0 0 9 11 (-82433318673011) false).map Grid.toRows)
private def box12313_15_gram21_left : Option (Grid 12) := box12313_15_gram21_leftRows.map Grid.ofRows
private theorem box12313_15_gram21_left_eq : splitChild? row12313Orientation.signs box12313_15_gram21_run0 0 0 9 11 (-82433318673011) false = box12313_15_gram21_left := by decide +kernel

private def box12313_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram21_run0 0 0 9 11 (-82433318673011) true).map Grid.toRows)
private def box12313_15_gram21_right : Option (Grid 12) := box12313_15_gram21_rightRows.map Grid.ofRows
private theorem box12313_15_gram21_right_eq : splitChild? row12313Orientation.signs box12313_15_gram21_run0 0 0 9 11 (-82433318673011) true = box12313_15_gram21_right := by decide +kernel

private def box12313_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram21_left.bind (run row12313Orientation.signs 32 0x31a2a382a14232414231a32121304310321032a8a27643755362a14240212130321065b965b853b832a8a3b75497b387a8b6a2b672b674a64296b2958295213087b986b985b975b974b964b972b997b692b6b295))).map Grid.toRows)
private def box12313_15_gram22_run0 : Option (Grid 12) := box12313_15_gram22_run0Rows.map Grid.ofRows
private theorem box12313_15_gram22_run0_eq : (box12313_15_gram21_left.bind (run row12313Orientation.signs 32 0x31a2a382a14232414231a32121304310321032a8a27643755362a14240212130321065b965b853b832a8a3b75497b387a8b6a2b672b674a64296b2958295213087b986b985b975b974b964b972b997b692b6b295)) = box12313_15_gram22_run0 := by decide +kernel

private def box12313_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram22_run0.bind (run row12313Orientation.signs 10 0x31a2a382a14232414231a32121304310321032a8))).map Grid.toRows)
private def box12313_15_gram22_run32 : Option (Grid 12) := box12313_15_gram22_run32Rows.map Grid.ofRows
private theorem box12313_15_gram22_run32_eq : (box12313_15_gram22_run0.bind (run row12313Orientation.signs 10 0x31a2a382a14232414231a32121304310321032a8)) = box12313_15_gram22_run32 := by decide +kernel

private theorem box12313_15_gram22_run : box12313_15_gram21_left.bind (run row12313Orientation.signs 42 0x31a2a382a14232414231a32121304310321032a8a27643755362a14240212130321065b965b853b832a8a3b75497b387a8b6a2b672b674a64296b2958295213087b986b985b975b974b964b972b997b692b6b295) = box12313_15_gram22_run32 :=
  run_from_eq row12313Orientation.signs 32 10 0x31a2a382a14232414231a32121304310321032a8a27643755362a14240212130321065b965b853b832a8a3b75497b387a8b6a2b672b674a64296b2958295213087b986b985b975b974b964b972b997b692b6b295 box12313_15_gram22_run0_eq (box12313_15_gram22_run32_eq)

def box12313_15_gram22 : Tree 12 := .close 42 0x31a2a382a14232414231a32121304310321032a8a27643755362a14240212130321065b965b853b832a8a3b75497b387a8b6a2b672b674a64296b2958295213087b986b985b975b974b964b972b997b692b6b295
private theorem box12313_15_gram22_checked : box12313_15_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram22_run (by decide +kernel)

private def box12313_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram21_right.bind (run row12313Orientation.signs 32 0x65212130321061ba32a8a3b761b7b19761975197b386a28691a4a1947183b1a291a281a251a2a1425142a132213065b965b832a8a3b763b7b387a8b6a2964296829587b986b985b964a9a9b697b6))).map Grid.toRows)
private def box12313_15_gram23_run0 : Option (Grid 12) := box12313_15_gram23_run0Rows.map Grid.ofRows
private theorem box12313_15_gram23_run0_eq : (box12313_15_gram21_right.bind (run row12313Orientation.signs 32 0x65212130321061ba32a8a3b761b7b19761975197b386a28691a4a1947183b1a291a281a251a2a1425142a132213065b965b832a8a3b763b7b387a8b6a2964296829587b986b985b964a9a9b697b6)) = box12313_15_gram23_run0 := by decide +kernel

private def box12313_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram23_run0.bind (run row12313Orientation.signs 7 0x65212130321061ba32a8a3b761b7))).map Grid.toRows)
private def box12313_15_gram23_run32 : Option (Grid 12) := box12313_15_gram23_run32Rows.map Grid.ofRows
private theorem box12313_15_gram23_run32_eq : (box12313_15_gram23_run0.bind (run row12313Orientation.signs 7 0x65212130321061ba32a8a3b761b7)) = box12313_15_gram23_run32 := by decide +kernel

private theorem box12313_15_gram23_run : box12313_15_gram21_right.bind (run row12313Orientation.signs 39 0x65212130321061ba32a8a3b761b7b19761975197b386a28691a4a1947183b1a291a281a251a2a1425142a132213065b965b832a8a3b763b7b387a8b6a2964296829587b986b985b964a9a9b697b6) = box12313_15_gram23_run32 :=
  run_from_eq row12313Orientation.signs 32 7 0x65212130321061ba32a8a3b761b7b19761975197b386a28691a4a1947183b1a291a281a251a2a1425142a132213065b965b832a8a3b763b7b387a8b6a2964296829587b986b985b964a9a9b697b6 box12313_15_gram23_run0_eq (box12313_15_gram23_run32_eq)

def box12313_15_gram23 : Tree 12 := .close 39 0x65212130321061ba32a8a3b761b7b19761975197b386a28691a4a1947183b1a291a281a251a2a1425142a132213065b965b832a8a3b763b7b387a8b6a2964296829587b986b985b964a9a9b697b6
private theorem box12313_15_gram23_checked : box12313_15_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram23_run (by decide +kernel)

def box12313_15_gram21 : Tree 12 := .split 14 0x321021303210213032a8a8b686b9a9b7a3b763b7a7b697b692b6b386 9 11 (-82433318673011) box12313_15_gram22 box12313_15_gram23
private theorem box12313_15_gram21_checked : box12313_15_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box12313_15_gram21_run box12313_15_gram21_left_eq box12313_15_gram21_right_eq box12313_15_gram22_checked box12313_15_gram23_checked

private def box12313_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram20_right.bind (run row12313Orientation.signs 15 0x32102130321021303210213053b832a8a3b7a8b686b965b8a9b7a7b697b6))).map Grid.toRows)
private def box12313_15_gram24_run0 : Option (Grid 12) := box12313_15_gram24_run0Rows.map Grid.ofRows
private theorem box12313_15_gram24_run0_eq : (box12313_15_gram20_right.bind (run row12313Orientation.signs 15 0x32102130321021303210213053b832a8a3b7a8b686b965b8a9b7a7b697b6)) = box12313_15_gram24_run0 := by decide +kernel

private theorem box12313_15_gram24_run : box12313_15_gram20_right.bind (run row12313Orientation.signs 15 0x32102130321021303210213053b832a8a3b7a8b686b965b8a9b7a7b697b6) = box12313_15_gram24_run0 :=
  box12313_15_gram24_run0_eq

private def box12313_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram24_run0 0 0 9 11 (-82433318673011) false).map Grid.toRows)
private def box12313_15_gram24_left : Option (Grid 12) := box12313_15_gram24_leftRows.map Grid.ofRows
private theorem box12313_15_gram24_left_eq : splitChild? row12313Orientation.signs box12313_15_gram24_run0 0 0 9 11 (-82433318673011) false = box12313_15_gram24_left := by decide +kernel

private def box12313_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_15_gram24_run0 0 0 9 11 (-82433318673011) true).map Grid.toRows)
private def box12313_15_gram24_right : Option (Grid 12) := box12313_15_gram24_rightRows.map Grid.ofRows
private theorem box12313_15_gram24_right_eq : splitChild? row12313Orientation.signs box12313_15_gram24_run0 0 0 9 11 (-82433318673011) true = box12313_15_gram24_right := by decide +kernel

private def box12313_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram24_left.bind (run row12313Orientation.signs 32 0x635232412130321053a832a8a3b763b7b387a8b687b6a596a29642968295437592655362213086b985b975b965b974a964a953b832a8a3b763b7b397a9b697b692b6))).map Grid.toRows)
private def box12313_15_gram25_run0 : Option (Grid 12) := box12313_15_gram25_run0Rows.map Grid.ofRows
private theorem box12313_15_gram25_run0_eq : (box12313_15_gram24_left.bind (run row12313Orientation.signs 32 0x635232412130321053a832a8a3b763b7b387a8b687b6a596a29642968295437592655362213086b985b975b965b974a964a953b832a8a3b763b7b397a9b697b692b6)) = box12313_15_gram25_run0 := by decide +kernel

private def box12313_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram25_run0.bind (run row12313Orientation.signs 1 0x6352))).map Grid.toRows)
private def box12313_15_gram25_run32 : Option (Grid 12) := box12313_15_gram25_run32Rows.map Grid.ofRows
private theorem box12313_15_gram25_run32_eq : (box12313_15_gram25_run0.bind (run row12313Orientation.signs 1 0x6352)) = box12313_15_gram25_run32 := by decide +kernel

private theorem box12313_15_gram25_run : box12313_15_gram24_left.bind (run row12313Orientation.signs 33 0x635232412130321053a832a8a3b763b7b387a8b687b6a596a29642968295437592655362213086b985b975b965b974a964a953b832a8a3b763b7b397a9b697b692b6) = box12313_15_gram25_run32 :=
  run_from_eq row12313Orientation.signs 32 1 0x635232412130321053a832a8a3b763b7b387a8b687b6a596a29642968295437592655362213086b985b975b965b974a964a953b832a8a3b763b7b397a9b697b692b6 box12313_15_gram25_run0_eq (box12313_15_gram25_run32_eq)

def box12313_15_gram25 : Tree 12 := .close 33 0x635232412130321053a832a8a3b763b7b387a8b687b6a596a29642968295437592655362213086b985b975b965b974a964a953b832a8a3b763b7b397a9b697b692b6
private theorem box12313_15_gram25_checked : box12313_15_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_15_gram25_run (by decide +kernel)

private def box12313_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram24_right.bind (run row12313Orientation.signs 19 0x3241213032a8a3b7b387a8b6a2964296829543759265536287b986b975b965b974a9a9b697b6))).map Grid.toRows)
private def box12313_15_gram26_run0 : Option (Grid 12) := box12313_15_gram26_run0Rows.map Grid.ofRows
private theorem box12313_15_gram26_run0_eq : (box12313_15_gram24_right.bind (run row12313Orientation.signs 19 0x3241213032a8a3b7b387a8b6a2964296829543759265536287b986b975b965b974a9a9b697b6)) = box12313_15_gram26_run0 := by decide +kernel

private theorem box12313_15_gram26_run : box12313_15_gram24_right.bind (run row12313Orientation.signs 19 0x3241213032a8a3b7b387a8b6a2964296829543759265536287b986b975b965b974a9a9b697b6) = box12313_15_gram26_run0 :=
  box12313_15_gram26_run0_eq

def box12313_15_gram26 : Tree 12 := .close 19 0x3241213032a8a3b7b387a8b6a2964296829543759265536287b986b975b965b974a9a9b697b6
private theorem box12313_15_gram26_checked : box12313_15_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram26_run (by decide +kernel)

def box12313_15_gram24 : Tree 12 := .split 15 0x32102130321021303210213053b832a8a3b7a8b686b965b8a9b7a7b697b6 9 11 (-82433318673011) box12313_15_gram25 box12313_15_gram26
private theorem box12313_15_gram24_checked : box12313_15_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram24_run box12313_15_gram24_left_eq box12313_15_gram24_right_eq box12313_15_gram25_checked box12313_15_gram26_checked

def box12313_15_gram20 : Tree 12 := .split 6 0x87a674a6829586b985b964b9 6 11 (-83293727974209) box12313_15_gram21 box12313_15_gram24
private theorem box12313_15_gram20_checked : box12313_15_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram20_run box12313_15_gram20_left_eq box12313_15_gram20_right_eq box12313_15_gram21_checked box12313_15_gram24_checked

def box12313_15_gram16 : Tree 12 := .split 2 0xa7b682b6 9 11 (-92944708016893) box12313_15_gram17 box12313_15_gram20
private theorem box12313_15_gram16_checked : box12313_15_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram16_run box12313_15_gram16_left_eq box12313_15_gram16_right_eq box12313_15_gram17_checked box12313_15_gram20_checked

def box12313_15_gram8 : Tree 12 := .split 3 0x829585b992b6 6 11 (-93977199178330) box12313_15_gram9 box12313_15_gram16
private theorem box12313_15_gram8_checked : box12313_15_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box12313_15_gram8_run box12313_15_gram8_left_eq box12313_15_gram8_right_eq box12313_15_gram9_checked box12313_15_gram16_checked

private def box12313_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram7_right.bind (run row12313Orientation.signs 2 0xb89585b9))).map Grid.toRows)
private def box12313_15_gram27_run0 : Option (Grid 12) := box12313_15_gram27_run0Rows.map Grid.ofRows
private theorem box12313_15_gram27_run0_eq : (box12313_15_gram7_right.bind (run row12313Orientation.signs 2 0xb89585b9)) = box12313_15_gram27_run0 := by decide +kernel

private theorem box12313_15_gram27_run : box12313_15_gram7_right.bind (run row12313Orientation.signs 2 0xb89585b9) = box12313_15_gram27_run0 :=
  box12313_15_gram27_run0_eq

def box12313_15_gram27 : Tree 12 := .close 2 0xb89585b9
private theorem box12313_15_gram27_checked : box12313_15_gram27.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram27_run (by decide +kernel)

def box12313_15_gram7 : Tree 12 := .split 2 0x63b7b386 9 11 (-71921929329129) box12313_15_gram8 box12313_15_gram27
private theorem box12313_15_gram7_checked : box12313_15_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box12313_15_gram7_run box12313_15_gram7_left_eq box12313_15_gram7_right_eq box12313_15_gram8_checked box12313_15_gram27_checked

private def box12313_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_15_gram6_right.bind (run row12313Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12313_15_gram28_run0 : Option (Grid 12) := box12313_15_gram28_run0Rows.map Grid.ofRows
private theorem box12313_15_gram28_run0_eq : (box12313_15_gram6_right.bind (run row12313Orientation.signs 2 0xa6b7a7b6)) = box12313_15_gram28_run0 := by decide +kernel

private theorem box12313_15_gram28_run : box12313_15_gram6_right.bind (run row12313Orientation.signs 2 0xa6b7a7b6) = box12313_15_gram28_run0 :=
  box12313_15_gram28_run0_eq

def box12313_15_gram28 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12313_15_gram28_checked : box12313_15_gram28.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box12313_15_gram28_run (by decide +kernel)

def box12313_15_gram6 : Tree 12 := .split 0 0x0 6 11 (-72610256770087) box12313_15_gram7 box12313_15_gram28
private theorem box12313_15_gram6_checked : box12313_15_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram6_run box12313_15_gram6_left_eq box12313_15_gram6_right_eq box12313_15_gram7_checked box12313_15_gram28_checked

def box12313_15_gram4 : Tree 12 := .split 1 0xa7b6 9 11 (-113967486704656) box12313_15_gram5 box12313_15_gram6
private theorem box12313_15_gram4_checked : box12313_15_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_15_gram4_run box12313_15_gram4_left_eq box12313_15_gram4_right_eq box12313_15_gram5_checked box12313_15_gram6_checked

def box12313_15_gram0 : Tree 12 := .split 7 0x3210213032102130b9a8a386a054 6 11 (-115344141586572) box12313_15_gram1 box12313_15_gram4
private theorem box12313_15_gram0_checked : box12313_15_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_15_start = true :=
  Tree.checkToFrom_split_eq box12313_15_gram0_run box12313_15_gram0_left_eq box12313_15_gram0_right_eq box12313_15_gram1_checked box12313_15_gram4_checked

def box12313_15 : CoherenceTree 12 := .box box12313_15_gram0

theorem box12313_15_checked : box12313_15.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12313_15_gram0)
    box12313_15_start_eq box12313_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
