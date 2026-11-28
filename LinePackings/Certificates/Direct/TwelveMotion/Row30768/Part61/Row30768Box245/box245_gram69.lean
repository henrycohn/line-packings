module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

/-! # Motion replay on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram68_left.bind (run (encodedSigns sides) 32 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a186819573947154918370828672638194518731763175318031759091708195715491839083b173805370826381504187317531803140317590439781958095739490534351504140317310))).map Grid.toRows)
private def box245_gram69_run0 : Option (Grid 12) := box245_gram69_run0Rows.map Grid.ofRows
private theorem box245_gram69_run0_eq : (box245_gram68_left.bind (run (encodedSigns sides) 32 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a186819573947154918370828672638194518731763175318031759091708195715491839083b173805370826381504187317531803140317590439781958095739490534351504140317310)) = box245_gram69_run0 := by decide +kernel

private def box245_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram69_run0.bind (run (encodedSigns sides) 32 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a18681957394715491837082))).map Grid.toRows)
private def box245_gram69_run32 : Option (Grid 12) := box245_gram69_run32Rows.map Grid.ofRows
private theorem box245_gram69_run32_eq : (box245_gram69_run0.bind (run (encodedSigns sides) 32 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a18681957394715491837082)) = box245_gram69_run32 := by decide +kernel

private def box245_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram69_run32.bind (run (encodedSigns sides) 21 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b871945187317631))).map Grid.toRows)
private def box245_gram69_run64 : Option (Grid 12) := box245_gram69_run64Rows.map Grid.ofRows
private theorem box245_gram69_run64_eq : (box245_gram69_run32.bind (run (encodedSigns sides) 21 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b871945187317631)) = box245_gram69_run64 := by decide +kernel

private theorem box245_gram69_run : box245_gram68_left.bind (run (encodedSigns sides) 85 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a186819573947154918370828672638194518731763175318031759091708195715491839083b173805370826381504187317531803140317590439781958095739490534351504140317310) = box245_gram69_run64 :=
  run_from_eq (encodedSigns sides) 32 53 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a186819573947154918370828672638194518731763175318031759091708195715491839083b173805370826381504187317531803140317590439781958095739490534351504140317310 box245_gram69_run0_eq (run_from_eq (encodedSigns sides) 32 21 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a18681957394715491837082 box245_gram69_run32_eq (box245_gram69_run64_eq))

private def box245_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram69_run64 0 0 3 5 (-102881267890192) false).map Grid.toRows)
private def box245_gram69_left : Option (Grid 12) := box245_gram69_leftRows.map Grid.ofRows
private theorem box245_gram69_left_eq : splitChild? (encodedSigns sides) box245_gram69_run64 0 0 3 5 (-102881267890192) false = box245_gram69_left := by decide +kernel

private def box245_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram69_run64 0 0 3 5 (-102881267890192) true).map Grid.toRows)
private def box245_gram69_right : Option (Grid 12) := box245_gram69_rightRows.map Grid.ofRows
private theorem box245_gram69_right_eq : splitChild? (encodedSigns sides) box245_gram69_run64 0 0 3 5 (-102881267890192) true = box245_gram69_right := by decide +kernel

private def box245_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram69_left.bind (run (encodedSigns sides) 32 0x43a6a9538672b09163817631643143a6b1868195715491836381b87186728731763175316431917043a6b18681957394a5747154918370826381b8719451a73187316431759081959183908398538053))).map Grid.toRows)
private def box245_gram70_run0 : Option (Grid 12) := box245_gram70_run0Rows.map Grid.ofRows
private theorem box245_gram70_run0_eq : (box245_gram69_left.bind (run (encodedSigns sides) 32 0x43a6a9538672b09163817631643143a6b1868195715491836381b87186728731763175316431917043a6b18681957394a5747154918370826381b8719451a73187316431759081959183908398538053)) = box245_gram70_run0 := by decide +kernel

private def box245_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram70_run0.bind (run (encodedSigns sides) 8 0x43a6a9538672b09163817631643143a6))).map Grid.toRows)
private def box245_gram70_run32 : Option (Grid 12) := box245_gram70_run32Rows.map Grid.ofRows
private theorem box245_gram70_run32_eq : (box245_gram70_run0.bind (run (encodedSigns sides) 8 0x43a6a9538672b09163817631643143a6)) = box245_gram70_run32 := by decide +kernel

private theorem box245_gram70_run : box245_gram69_left.bind (run (encodedSigns sides) 40 0x43a6a9538672b09163817631643143a6b1868195715491836381b87186728731763175316431917043a6b18681957394a5747154918370826381b8719451a73187316431759081959183908398538053) = box245_gram70_run32 :=
  run_from_eq (encodedSigns sides) 32 8 0x43a6a9538672b09163817631643143a6b1868195715491836381b87186728731763175316431917043a6b18681957394a5747154918370826381b8719451a73187316431759081959183908398538053 box245_gram70_run0_eq (box245_gram70_run32_eq)

private def box245_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram70_run32 0 0 1 3 (40256643914948) false).map Grid.toRows)
private def box245_gram70_left : Option (Grid 12) := box245_gram70_leftRows.map Grid.ofRows
private theorem box245_gram70_left_eq : splitChild? (encodedSigns sides) box245_gram70_run32 0 0 1 3 (40256643914948) false = box245_gram70_left := by decide +kernel

private def box245_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram70_run32 0 0 1 3 (40256643914948) true).map Grid.toRows)
private def box245_gram70_right : Option (Grid 12) := box245_gram70_rightRows.map Grid.ofRows
private theorem box245_gram70_right_eq : splitChild? (encodedSigns sides) box245_gram70_run32 0 0 1 3 (40256643914948) true = box245_gram70_right := by decide +kernel

private def box245_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram70_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a793a7439743a643a143638173514351753165316431b5907310))).map Grid.toRows)
private def box245_gram71_run0 : Option (Grid 12) := box245_gram71_run0Rows.map Grid.ofRows
private theorem box245_gram71_run0_eq : (box245_gram70_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a793a7439743a643a143638173514351753165316431b5907310)) = box245_gram71_run0 := by decide +kernel

private theorem box245_gram71_run : box245_gram70_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a793a7439743a643a143638173514351753165316431b5907310) = box245_gram71_run0 :=
  box245_gram71_run0_eq

def box245_gram71 : Tree 12 := .close 19 0x31b6b3a6b3a563a5b1a5a574a793a7439743a643a143638173514351753165316431b5907310
private theorem box245_gram71_checked : box245_gram71.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram70_left = true :=
  Tree.checkToFrom_close_eq box245_gram71_run (by decide +kernel)

private def box245_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram70_right.bind (run (encodedSigns sides) 23 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b590b1a8a18663a47394a893a943a143867243517631))).map Grid.toRows)
private def box245_gram72_run0 : Option (Grid 12) := box245_gram72_run0Rows.map Grid.ofRows
private theorem box245_gram72_run0_eq : (box245_gram70_right.bind (run (encodedSigns sides) 23 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b590b1a8a18663a47394a893a943a143867243517631)) = box245_gram72_run0 := by decide +kernel

private theorem box245_gram72_run : box245_gram70_right.bind (run (encodedSigns sides) 23 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b590b1a8a18663a47394a893a943a143867243517631) = box245_gram72_run0 :=
  box245_gram72_run0_eq

def box245_gram72 : Tree 12 := .close 23 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b590b1a8a18663a47394a893a943a143867243517631
private theorem box245_gram72_checked : box245_gram72.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram70_right = true :=
  Tree.checkToFrom_close_eq box245_gram72_run (by decide +kernel)

def box245_gram70 : Tree 12 := .split 40 0x43a6a9538672b09163817631643143a6b1868195715491836381b87186728731763175316431917043a6b18681957394a5747154918370826381b8719451a73187316431759081959183908398538053 1 3 (40256643914948) box245_gram71 box245_gram72
private theorem box245_gram70_checked : box245_gram70.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram69_left = true :=
  Tree.checkToFrom_split_eq box245_gram70_run box245_gram70_left_eq box245_gram70_right_eq box245_gram71_checked box245_gram72_checked

private def box245_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram69_right.bind (run (encodedSigns sides) 32 0xb1a8b186b8a5b865a574a893a953a1538672b861a73176316531b570317065a8b1a8b8a563a58195b0657394a5747154a8938793a95398539153a743a143867273514351a7317631753165316031b5707350))).map Grid.toRows)
private def box245_gram73_run0 : Option (Grid 12) := box245_gram73_run0Rows.map Grid.ofRows
private theorem box245_gram73_run0_eq : (box245_gram69_right.bind (run (encodedSigns sides) 32 0xb1a8b186b8a5b865a574a893a953a1538672b861a73176316531b570317065a8b1a8b8a563a58195b0657394a5747154a8938793a95398539153a743a143867273514351a7317631753165316031b5707350)) = box245_gram73_run0 := by decide +kernel

private def box245_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram73_run0.bind (run (encodedSigns sides) 9 0xb1a8b186b8a5b865a574a893a953a1538672))).map Grid.toRows)
private def box245_gram73_run32 : Option (Grid 12) := box245_gram73_run32Rows.map Grid.ofRows
private theorem box245_gram73_run32_eq : (box245_gram73_run0.bind (run (encodedSigns sides) 9 0xb1a8b186b8a5b865a574a893a953a1538672)) = box245_gram73_run32 := by decide +kernel

private theorem box245_gram73_run : box245_gram69_right.bind (run (encodedSigns sides) 41 0xb1a8b186b8a5b865a574a893a953a1538672b861a73176316531b570317065a8b1a8b8a563a58195b0657394a5747154a8938793a95398539153a743a143867273514351a7317631753165316031b5707350) = box245_gram73_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0xb1a8b186b8a5b865a574a893a953a1538672b861a73176316531b570317065a8b1a8b8a563a58195b0657394a5747154a8938793a95398539153a743a143867273514351a7317631753165316031b5707350 box245_gram73_run0_eq (box245_gram73_run32_eq)

def box245_gram73 : Tree 12 := .close 41 0xb1a8b186b8a5b865a574a893a953a1538672b861a73176316531b570317065a8b1a8b8a563a58195b0657394a5747154a8938793a95398539153a743a143867273514351a7317631753165316031b5707350
private theorem box245_gram73_checked : box245_gram73.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram69_right = true :=
  Tree.checkToFrom_close_eq box245_gram73_run (by decide +kernel)

def box245_gram69 : Tree 12 := .split 85 0xa1436381b0717590917043a6b186a1868195a985a574715491839083708286726381b87194518731763175316431b03180317590a73043a6b186b8a581957394715491839083708286726381b87194518731763175316431a03180319170a186819573947154918370828672638194518731763175318031759091708195715491839083b173805370826381504187317531803140317590439781958095739490534351504140317310 3 5 (-102881267890192) box245_gram70 box245_gram73
theorem box245_gram69_checked : box245_gram69.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram68_left = true :=
  Tree.checkToFrom_split_eq box245_gram69_run box245_gram69_left_eq box245_gram69_right_eq box245_gram70_checked box245_gram73_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
