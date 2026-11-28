module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram934_left.bind (run row27686Orientation.signs 3 0x954154717031))).map Grid.toRows)
private def box27686_8_gram935_run0 : Option (Grid 12) := box27686_8_gram935_run0Rows.map Grid.ofRows
private theorem box27686_8_gram935_run0_eq : (box27686_8_gram934_left.bind (run row27686Orientation.signs 3 0x954154717031)) = box27686_8_gram935_run0 := by decide +kernel

private theorem box27686_8_gram935_run : box27686_8_gram934_left.bind (run row27686Orientation.signs 3 0x954154717031) = box27686_8_gram935_run0 :=
  box27686_8_gram935_run0_eq

private def box27686_8_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram935_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram935_left : Option (Grid 12) := box27686_8_gram935_leftRows.map Grid.ofRows
private theorem box27686_8_gram935_left_eq : splitChild? row27686Orientation.signs box27686_8_gram935_run0 0 0 1 10 (135120817922785) false = box27686_8_gram935_left := by decide +kernel

private def box27686_8_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram935_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram935_right : Option (Grid 12) := box27686_8_gram935_rightRows.map Grid.ofRows
private theorem box27686_8_gram935_right_eq : splitChild? row27686Orientation.signs box27686_8_gram935_run0 0 0 1 10 (135120817922785) true = box27686_8_gram935_right := by decide +kernel

private def box27686_8_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram935_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_8_gram936_run0 : Option (Grid 12) := box27686_8_gram936_run0Rows.map Grid.ofRows
private theorem box27686_8_gram936_run0_eq : (box27686_8_gram935_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_8_gram936_run0 := by decide +kernel

private theorem box27686_8_gram936_run : box27686_8_gram935_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_8_gram936_run0 :=
  box27686_8_gram936_run0_eq

private def box27686_8_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram936_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram936_left : Option (Grid 12) := box27686_8_gram936_leftRows.map Grid.ofRows
private theorem box27686_8_gram936_left_eq : splitChild? row27686Orientation.signs box27686_8_gram936_run0 0 0 3 7 (97007395969161) false = box27686_8_gram936_left := by decide +kernel

private def box27686_8_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram936_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram936_right : Option (Grid 12) := box27686_8_gram936_rightRows.map Grid.ofRows
private theorem box27686_8_gram936_right_eq : splitChild? row27686Orientation.signs box27686_8_gram936_run0 0 0 3 7 (97007395969161) true = box27686_8_gram936_right := by decide +kernel

private def box27686_8_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram936_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_8_gram937_run0 : Option (Grid 12) := box27686_8_gram937_run0Rows.map Grid.ofRows
private theorem box27686_8_gram937_run0_eq : (box27686_8_gram936_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_8_gram937_run0 := by decide +kernel

private theorem box27686_8_gram937_run : box27686_8_gram936_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_8_gram937_run0 :=
  box27686_8_gram937_run0_eq

private def box27686_8_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram937_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram937_left : Option (Grid 12) := box27686_8_gram937_leftRows.map Grid.ofRows
private theorem box27686_8_gram937_left_eq : splitChild? row27686Orientation.signs box27686_8_gram937_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram937_left := by decide +kernel

private def box27686_8_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram937_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram937_right : Option (Grid 12) := box27686_8_gram937_rightRows.map Grid.ofRows
private theorem box27686_8_gram937_right_eq : splitChild? row27686Orientation.signs box27686_8_gram937_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram937_right := by decide +kernel

private def box27686_8_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram937_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a1874190318490b39881939173984091749783807387a184a081939840849352738073403184a03270984084a787a380a38493a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram938_run0 : Option (Grid 12) := box27686_8_gram938_run0Rows.map Grid.ofRows
private theorem box27686_8_gram938_run0_eq : (box27686_8_gram937_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a1874190318490b39881939173984091749783807387a184a081939840849352738073403184a03270984084a787a380a38493a073914375a1a471a371537143717031)) = box27686_8_gram938_run0 := by decide +kernel

private def box27686_8_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram938_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a18741))).map Grid.toRows)
private def box27686_8_gram938_run32 : Option (Grid 12) := box27686_8_gram938_run32Rows.map Grid.ofRows
private theorem box27686_8_gram938_run32_eq : (box27686_8_gram938_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a18741)) = box27686_8_gram938_run32 := by decide +kernel

private def box27686_8_gram938_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram938_run32.bind (run row27686Orientation.signs 1 0x97b5))).map Grid.toRows)
private def box27686_8_gram938_run64 : Option (Grid 12) := box27686_8_gram938_run64Rows.map Grid.ofRows
private theorem box27686_8_gram938_run64_eq : (box27686_8_gram938_run32.bind (run row27686Orientation.signs 1 0x97b5)) = box27686_8_gram938_run64 := by decide +kernel

private theorem box27686_8_gram938_run : box27686_8_gram937_left.bind (run row27686Orientation.signs 65 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a1874190318490b39881939173984091749783807387a184a081939840849352738073403184a03270984084a787a380a38493a073914375a1a471a371537143717031) = box27686_8_gram938_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a1874190318490b39881939173984091749783807387a184a081939840849352738073403184a03270984084a787a380a38493a073914375a1a471a371537143717031 box27686_8_gram938_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a18741 box27686_8_gram938_run32_eq (box27686_8_gram938_run64_eq))

def box27686_8_gram938 : Tree 12 := .close 65 0x97b5b7959783b753b56287a1b781b281b5719571827187312180b398b19882a7b18481939173b781874197318490984084a79174b7939783b1838273807387a1874190318490b39881939173984091749783807387a184a081939840849352738073403184a03270984084a787a380a38493a073914375a1a471a371537143717031
private theorem box27686_8_gram938_checked : box27686_8_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram937_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram938_run (by decide +kernel)

private def box27686_8_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram937_right.bind (run row27686Orientation.signs 21 0x84a0849381939840849380739143403184a03270984084a743a787a380a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_8_gram939_run0 : Option (Grid 12) := box27686_8_gram939_run0Rows.map Grid.ofRows
private theorem box27686_8_gram939_run0_eq : (box27686_8_gram937_right.bind (run row27686Orientation.signs 21 0x84a0849381939840849380739143403184a03270984084a743a787a380a3a073a072a471a37143717031)) = box27686_8_gram939_run0 := by decide +kernel

private theorem box27686_8_gram939_run : box27686_8_gram937_right.bind (run row27686Orientation.signs 21 0x84a0849381939840849380739143403184a03270984084a743a787a380a3a073a072a471a37143717031) = box27686_8_gram939_run0 :=
  box27686_8_gram939_run0_eq

private def box27686_8_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram939_run0 0 0 1 10 (123399230123297) false).map Grid.toRows)
private def box27686_8_gram939_left : Option (Grid 12) := box27686_8_gram939_leftRows.map Grid.ofRows
private theorem box27686_8_gram939_left_eq : splitChild? row27686Orientation.signs box27686_8_gram939_run0 0 0 1 10 (123399230123297) false = box27686_8_gram939_left := by decide +kernel

private def box27686_8_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram939_run0 0 0 1 10 (123399230123297) true).map Grid.toRows)
private def box27686_8_gram939_right : Option (Grid 12) := box27686_8_gram939_rightRows.map Grid.ofRows
private theorem box27686_8_gram939_right_eq : splitChild? row27686Orientation.signs box27686_8_gram939_run0 0 0 1 10 (123399230123297) true = box27686_8_gram939_right := by decide +kernel

private def box27686_8_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram939_left.bind (run row27686Orientation.signs 32 0x52b6b273b792b781973192a0a980b398b597b297b184917497838073b79287a1b781957192a08490a980a9409840b184b7938193b18352739173874197319031b39891749783a273a0738073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_8_gram940_run0 : Option (Grid 12) := box27686_8_gram940_run0Rows.map Grid.ofRows
private theorem box27686_8_gram940_run0_eq : (box27686_8_gram939_left.bind (run row27686Orientation.signs 32 0x52b6b273b792b781973192a0a980b398b597b297b184917497838073b79287a1b781957192a08490a980a9409840b184b7938193b18352739173874197319031b39891749783a273a0738073984387a175a184a1a471a371)) = box27686_8_gram940_run0 := by decide +kernel

private def box27686_8_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram940_run0.bind (run row27686Orientation.signs 12 0x52b6b273b792b781973192a0a980b398b597b297b1849174))).map Grid.toRows)
private def box27686_8_gram940_run32 : Option (Grid 12) := box27686_8_gram940_run32Rows.map Grid.ofRows
private theorem box27686_8_gram940_run32_eq : (box27686_8_gram940_run0.bind (run row27686Orientation.signs 12 0x52b6b273b792b781973192a0a980b398b597b297b1849174)) = box27686_8_gram940_run32 := by decide +kernel

private theorem box27686_8_gram940_run : box27686_8_gram939_left.bind (run row27686Orientation.signs 44 0x52b6b273b792b781973192a0a980b398b597b297b184917497838073b79287a1b781957192a08490a980a9409840b184b7938193b18352739173874197319031b39891749783a273a0738073984387a175a184a1a471a371) = box27686_8_gram940_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b273b792b781973192a0a980b398b597b297b184917497838073b79287a1b781957192a08490a980a9409840b184b7938193b18352739173874197319031b39891749783a273a0738073984387a175a184a1a471a371 box27686_8_gram940_run0_eq (box27686_8_gram940_run32_eq)

def box27686_8_gram940 : Tree 12 := .close 44 0x52b6b273b792b781973192a0a980b398b597b297b184917497838073b79287a1b781957192a08490a980a9409840b184b7938193b18352739173874197319031b39891749783a273a0738073984387a175a184a1a471a371
private theorem box27686_8_gram940_checked : box27686_8_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram939_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram940_run (by decide +kernel)

private def box27686_8_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram939_right.bind (run row27686Orientation.signs 32 0x957676959675976595629671762196b861a5a621862161a5a6536352637298407692967284a092a0a980a94082a797838273807387a1a0519741503121a78193a273527395439143957154715371213043a732a7978375a1a471a371))).map Grid.toRows)
private def box27686_8_gram941_run0 : Option (Grid 12) := box27686_8_gram941_run0Rows.map Grid.ofRows
private theorem box27686_8_gram941_run0_eq : (box27686_8_gram939_right.bind (run row27686Orientation.signs 32 0x957676959675976595629671762196b861a5a621862161a5a6536352637298407692967284a092a0a980a94082a797838273807387a1a0519741503121a78193a273527395439143957154715371213043a732a7978375a1a471a371)) = box27686_8_gram941_run0 := by decide +kernel

private def box27686_8_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram941_run0.bind (run row27686Orientation.signs 14 0x957676959675976595629671762196b861a5a621862161a5a6536352))).map Grid.toRows)
private def box27686_8_gram941_run32 : Option (Grid 12) := box27686_8_gram941_run32Rows.map Grid.ofRows
private theorem box27686_8_gram941_run32_eq : (box27686_8_gram941_run0.bind (run row27686Orientation.signs 14 0x957676959675976595629671762196b861a5a621862161a5a6536352)) = box27686_8_gram941_run32 := by decide +kernel

private theorem box27686_8_gram941_run : box27686_8_gram939_right.bind (run row27686Orientation.signs 46 0x957676959675976595629671762196b861a5a621862161a5a6536352637298407692967284a092a0a980a94082a797838273807387a1a0519741503121a78193a273527395439143957154715371213043a732a7978375a1a471a371) = box27686_8_gram941_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x957676959675976595629671762196b861a5a621862161a5a6536352637298407692967284a092a0a980a94082a797838273807387a1a0519741503121a78193a273527395439143957154715371213043a732a7978375a1a471a371 box27686_8_gram941_run0_eq (box27686_8_gram941_run32_eq)

def box27686_8_gram941 : Tree 12 := .close 46 0x957676959675976595629671762196b861a5a621862161a5a6536352637298407692967284a092a0a980a94082a797838273807387a1a0519741503121a78193a273527395439143957154715371213043a732a7978375a1a471a371
private theorem box27686_8_gram941_checked : box27686_8_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram939_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram941_run (by decide +kernel)

def box27686_8_gram939 : Tree 12 := .split 21 0x84a0849381939840849380739143403184a03270984084a743a787a380a3a073a072a471a37143717031 1 10 (123399230123297) box27686_8_gram940 box27686_8_gram941
private theorem box27686_8_gram939_checked : box27686_8_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram937_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram939_run box27686_8_gram939_left_eq box27686_8_gram939_right_eq box27686_8_gram940_checked box27686_8_gram941_checked

def box27686_8_gram937 : Tree 12 := .split 3 0x923043a7a371 1 7 (-53069703326374) box27686_8_gram938 box27686_8_gram939
private theorem box27686_8_gram937_checked : box27686_8_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram936_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram937_run box27686_8_gram937_left_eq box27686_8_gram937_right_eq box27686_8_gram938_checked box27686_8_gram939_checked

private def box27686_8_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram936_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_8_gram942_run0 : Option (Grid 12) := box27686_8_gram942_run0Rows.map Grid.ofRows
private theorem box27686_8_gram942_run0_eq : (box27686_8_gram936_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_8_gram942_run0 := by decide +kernel

private theorem box27686_8_gram942_run : box27686_8_gram936_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_8_gram942_run0 :=
  box27686_8_gram942_run0_eq

private def box27686_8_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram942_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram942_left : Option (Grid 12) := box27686_8_gram942_leftRows.map Grid.ofRows
private theorem box27686_8_gram942_left_eq : splitChild? row27686Orientation.signs box27686_8_gram942_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram942_left := by decide +kernel

private def box27686_8_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram942_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram942_right : Option (Grid 12) := box27686_8_gram942_rightRows.map Grid.ofRows
private theorem box27686_8_gram942_right_eq : splitChild? row27686Orientation.signs box27686_8_gram942_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram942_right := by decide +kernel

private def box27686_8_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram942_left.bind (run row27686Orientation.signs 30 0x807387a1819387a0804384a0804384a098402130804384a0327080737051403184a587a38573a273a073914375a1a4715471a3714371327175317031))).map Grid.toRows)
private def box27686_8_gram943_run0 : Option (Grid 12) := box27686_8_gram943_run0Rows.map Grid.ofRows
private theorem box27686_8_gram943_run0_eq : (box27686_8_gram942_left.bind (run row27686Orientation.signs 30 0x807387a1819387a0804384a0804384a098402130804384a0327080737051403184a587a38573a273a073914375a1a4715471a3714371327175317031)) = box27686_8_gram943_run0 := by decide +kernel

private theorem box27686_8_gram943_run : box27686_8_gram942_left.bind (run row27686Orientation.signs 30 0x807387a1819387a0804384a0804384a098402130804384a0327080737051403184a587a38573a273a073914375a1a4715471a3714371327175317031) = box27686_8_gram943_run0 :=
  box27686_8_gram943_run0_eq

private def box27686_8_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram943_run0 0 0 1 10 (123399230123297) false).map Grid.toRows)
private def box27686_8_gram943_left : Option (Grid 12) := box27686_8_gram943_leftRows.map Grid.ofRows
private theorem box27686_8_gram943_left_eq : splitChild? row27686Orientation.signs box27686_8_gram943_run0 0 0 1 10 (123399230123297) false = box27686_8_gram943_left := by decide +kernel

private def box27686_8_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram943_run0 0 0 1 10 (123399230123297) true).map Grid.toRows)
private def box27686_8_gram943_right : Option (Grid 12) := box27686_8_gram943_rightRows.map Grid.ofRows
private theorem box27686_8_gram943_right_eq : splitChild? row27686Orientation.signs box27686_8_gram943_run0 0 0 1 10 (123399230123297) true = box27686_8_gram943_right := by decide +kernel

private def box27686_8_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram943_left.bind (run row27686Orientation.signs 14 0x9174917397a191a0a980a940a08491749783807387a1a471a0518490))).map Grid.toRows)
private def box27686_8_gram944_run0 : Option (Grid 12) := box27686_8_gram944_run0Rows.map Grid.ofRows
private theorem box27686_8_gram944_run0_eq : (box27686_8_gram943_left.bind (run row27686Orientation.signs 14 0x9174917397a191a0a980a940a08491749783807387a1a471a0518490)) = box27686_8_gram944_run0 := by decide +kernel

private theorem box27686_8_gram944_run : box27686_8_gram943_left.bind (run row27686Orientation.signs 14 0x9174917397a191a0a980a940a08491749783807387a1a471a0518490) = box27686_8_gram944_run0 :=
  box27686_8_gram944_run0_eq

def box27686_8_gram944 : Tree 12 := .close 14 0x9174917397a191a0a980a940a08491749783807387a1a471a0518490
private theorem box27686_8_gram944_checked : box27686_8_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram943_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram944_run (by decide +kernel)

private def box27686_8_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram943_right.bind (run row27686Orientation.signs 32 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a784938193527391438043769296726472607254715371a271705187414031602184a092a042a08490a980a9409740213043a732a761a59783a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_8_gram945_run0 : Option (Grid 12) := box27686_8_gram945_run0Rows.map Grid.ofRows
private theorem box27686_8_gram945_run0_eq : (box27686_8_gram943_right.bind (run row27686Orientation.signs 32 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a784938193527391438043769296726472607254715371a271705187414031602184a092a042a08490a980a9409740213043a732a761a59783a073807387a175a1a471a371a271a051)) = box27686_8_gram945_run0 := by decide +kernel

private def box27686_8_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram945_run0.bind (run row27686Orientation.signs 32 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a78493819352739143))).map Grid.toRows)
private def box27686_8_gram945_run32 : Option (Grid 12) := box27686_8_gram945_run32Rows.map Grid.ofRows
private theorem box27686_8_gram945_run32_eq : (box27686_8_gram945_run0.bind (run row27686Orientation.signs 32 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a78493819352739143)) = box27686_8_gram945_run32 := by decide +kernel

private def box27686_8_gram945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram945_run32.bind (run row27686Orientation.signs 9 0x605464826082608164714271826186217621))).map Grid.toRows)
private def box27686_8_gram945_run64 : Option (Grid 12) := box27686_8_gram945_run64Rows.map Grid.ofRows
private theorem box27686_8_gram945_run64_eq : (box27686_8_gram945_run32.bind (run row27686Orientation.signs 9 0x605464826082608164714271826186217621)) = box27686_8_gram945_run64 := by decide +kernel

private theorem box27686_8_gram945_run : box27686_8_gram943_right.bind (run row27686Orientation.signs 73 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a784938193527391438043769296726472607254715371a271705187414031602184a092a042a08490a980a9409740213043a732a761a59783a073807387a175a1a471a371a271a051) = box27686_8_gram945_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a784938193527391438043769296726472607254715371a271705187414031602184a092a042a08490a980a9409740213043a732a761a59783a073807387a175a1a471a371a271a051 box27686_8_gram945_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a78493819352739143 box27686_8_gram945_run32_eq (box27686_8_gram945_run64_eq))

def box27686_8_gram945 : Tree 12 := .close 73 0x60546482608260816471427182618621762182a0213086b996b842a732a761a581938073a65391439672635287a1a351435154315031862192a082a0a980a480327098409740632082a784938193527391438043769296726472607254715371a271705187414031602184a092a042a08490a980a9409740213043a732a761a59783a073807387a175a1a471a371a271a051
private theorem box27686_8_gram945_checked : box27686_8_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram943_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram945_run (by decide +kernel)

def box27686_8_gram943 : Tree 12 := .split 30 0x807387a1819387a0804384a0804384a098402130804384a0327080737051403184a587a38573a273a073914375a1a4715471a3714371327175317031 1 10 (123399230123297) box27686_8_gram944 box27686_8_gram945
private theorem box27686_8_gram943_checked : box27686_8_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram942_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram943_run box27686_8_gram943_left_eq box27686_8_gram943_right_eq box27686_8_gram944_checked box27686_8_gram945_checked

private def box27686_8_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram942_right.bind (run row27686Orientation.signs 21 0x8193984021308493a27380739143403184a03270984084a743a732a787a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_8_gram946_run0 : Option (Grid 12) := box27686_8_gram946_run0Rows.map Grid.ofRows
private theorem box27686_8_gram946_run0_eq : (box27686_8_gram942_right.bind (run row27686Orientation.signs 21 0x8193984021308493a27380739143403184a03270984084a743a732a787a3a0738073a471a37143717031)) = box27686_8_gram946_run0 := by decide +kernel

private theorem box27686_8_gram946_run : box27686_8_gram942_right.bind (run row27686Orientation.signs 21 0x8193984021308493a27380739143403184a03270984084a743a732a787a3a0738073a471a37143717031) = box27686_8_gram946_run0 :=
  box27686_8_gram946_run0_eq

private def box27686_8_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram946_run0 0 0 1 10 (123399230123297) false).map Grid.toRows)
private def box27686_8_gram946_left : Option (Grid 12) := box27686_8_gram946_leftRows.map Grid.ofRows
private theorem box27686_8_gram946_left_eq : splitChild? row27686Orientation.signs box27686_8_gram946_run0 0 0 1 10 (123399230123297) false = box27686_8_gram946_left := by decide +kernel

private def box27686_8_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram946_run0 0 0 1 10 (123399230123297) true).map Grid.toRows)
private def box27686_8_gram946_right : Option (Grid 12) := box27686_8_gram946_rightRows.map Grid.ofRows
private theorem box27686_8_gram946_right_eq : splitChild? row27686Orientation.signs box27686_8_gram946_run0 0 0 1 10 (123399230123297) true = box27686_8_gram946_right := by decide +kernel

private def box27686_8_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram946_left.bind (run row27686Orientation.signs 32 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a185a18571a0518731503192a08490a980a9409840b398819352739843914354715371973184a0849043a791749783b083a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_8_gram947_run0 : Option (Grid 12) := box27686_8_gram947_run0Rows.map Grid.ofRows
private theorem box27686_8_gram947_run0_eq : (box27686_8_gram946_left.bind (run row27686Orientation.signs 32 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a185a18571a0518731503192a08490a980a9409840b398819352739843914354715371973184a0849043a791749783b083a073807387a175a1a471a371a271a051)) = box27686_8_gram947_run0 := by decide +kernel

private def box27686_8_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram947_run0.bind (run row27686Orientation.signs 32 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a1))).map Grid.toRows)
private def box27686_8_gram947_run32 : Option (Grid 12) := box27686_8_gram947_run32Rows.map Grid.ofRows
private theorem box27686_8_gram947_run32_eq : (box27686_8_gram947_run0.bind (run row27686Orientation.signs 32 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a1)) = box27686_8_gram947_run32 := by decide +kernel

private def box27686_8_gram947_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram947_run32.bind (run row27686Orientation.signs 32 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073))).map Grid.toRows)
private def box27686_8_gram947_run64 : Option (Grid 12) := box27686_8_gram947_run64Rows.map Grid.ofRows
private theorem box27686_8_gram947_run64_eq : (box27686_8_gram947_run32.bind (run row27686Orientation.signs 32 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073)) = box27686_8_gram947_run64 := by decide +kernel

private def box27686_8_gram947_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram947_run64.bind (run row27686Orientation.signs 3 0xb065b0946084))).map Grid.toRows)
private def box27686_8_gram947_run96 : Option (Grid 12) := box27686_8_gram947_run96Rows.map Grid.ofRows
private theorem box27686_8_gram947_run96_eq : (box27686_8_gram947_run64.bind (run row27686Orientation.signs 3 0xb065b0946084)) = box27686_8_gram947_run96 := by decide +kernel

private theorem box27686_8_gram947_run : box27686_8_gram946_left.bind (run row27686Orientation.signs 99 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a185a18571a0518731503192a08490a980a9409840b398819352739843914354715371973184a0849043a791749783b083a073807387a175a1a471a371a271a051) = box27686_8_gram947_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a185a18571a0518731503192a08490a980a9409840b398819352739843914354715371973184a0849043a791749783b083a073807387a175a1a471a371a271a051 box27686_8_gram947_run0_eq (run_from_eq row27686Orientation.signs 32 35 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a1 box27686_8_gram947_run32_eq (run_from_eq row27686Orientation.signs 32 3 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073 box27686_8_gram947_run64_eq (box27686_8_gram947_run96_eq)))

def box27686_8_gram947 : Tree 12 := .close 99 0xb065b09460848073b45364926472b56287a1b481b28140818271903184a092a042a08490a980a940984086b9b398b19843a782a742a7b597b19752b6b2a38193917381738073b792967287a1ba81b7814081b571957187419731903184a092a08490a980a4809840b398b198b197b785b1849174b7939783b183857381738073b792769287a185a18571a0518731503192a08490a980a9409840b398819352739843914354715371973184a0849043a791749783b083a073807387a175a1a471a371a271a051
private theorem box27686_8_gram947_checked : box27686_8_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram946_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram947_run (by decide +kernel)

private def box27686_8_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram946_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a796a586a561a58571a271a0515031a621a94098402130321021a761a584939543a072957154715371a271a62184a0213032a721a761a5a98397838573a073807387a175a1a371a271a051))).map Grid.toRows)
private def box27686_8_gram948_run0 : Option (Grid 12) := box27686_8_gram948_run0Rows.map Grid.ofRows
private theorem box27686_8_gram948_run0_eq : (box27686_8_gram946_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a796a586a561a58571a271a0515031a621a94098402130321021a761a584939543a072957154715371a271a62184a0213032a721a761a5a98397838573a073807387a175a1a371a271a051)) = box27686_8_gram948_run0 := by decide +kernel

private def box27686_8_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram948_run0.bind (run row27686Orientation.signs 12 0x862182a02130321086b996b821a796a586a561a58571a271))).map Grid.toRows)
private def box27686_8_gram948_run32 : Option (Grid 12) := box27686_8_gram948_run32Rows.map Grid.ofRows
private theorem box27686_8_gram948_run32_eq : (box27686_8_gram948_run0.bind (run row27686Orientation.signs 12 0x862182a02130321086b996b821a796a586a561a58571a271)) = box27686_8_gram948_run32 := by decide +kernel

private theorem box27686_8_gram948_run : box27686_8_gram946_right.bind (run row27686Orientation.signs 44 0x862182a02130321086b996b821a796a586a561a58571a271a0515031a621a94098402130321021a761a584939543a072957154715371a271a62184a0213032a721a761a5a98397838573a073807387a175a1a371a271a051) = box27686_8_gram948_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862182a02130321086b996b821a796a586a561a58571a271a0515031a621a94098402130321021a761a584939543a072957154715371a271a62184a0213032a721a761a5a98397838573a073807387a175a1a371a271a051 box27686_8_gram948_run0_eq (box27686_8_gram948_run32_eq)

def box27686_8_gram948 : Tree 12 := .close 44 0x862182a02130321086b996b821a796a586a561a58571a271a0515031a621a94098402130321021a761a584939543a072957154715371a271a62184a0213032a721a761a5a98397838573a073807387a175a1a371a271a051
private theorem box27686_8_gram948_checked : box27686_8_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram946_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram948_run (by decide +kernel)

def box27686_8_gram946 : Tree 12 := .split 21 0x8193984021308493a27380739143403184a03270984084a743a732a787a3a0738073a471a37143717031 1 10 (123399230123297) box27686_8_gram947 box27686_8_gram948
private theorem box27686_8_gram946_checked : box27686_8_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram942_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram946_run box27686_8_gram946_left_eq box27686_8_gram946_right_eq box27686_8_gram947_checked box27686_8_gram948_checked

def box27686_8_gram942 : Tree 12 := .split 1 0x9230 1 7 (-53069703326374) box27686_8_gram943 box27686_8_gram946
private theorem box27686_8_gram942_checked : box27686_8_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram936_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram942_run box27686_8_gram942_left_eq box27686_8_gram942_right_eq box27686_8_gram943_checked box27686_8_gram946_checked

def box27686_8_gram936 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (97007395969161) box27686_8_gram937 box27686_8_gram942
private theorem box27686_8_gram936_checked : box27686_8_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram935_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram936_run box27686_8_gram936_left_eq box27686_8_gram936_right_eq box27686_8_gram937_checked box27686_8_gram942_checked

private def box27686_8_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram935_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1))).map Grid.toRows)
private def box27686_8_gram949_run0 : Option (Grid 12) := box27686_8_gram949_run0Rows.map Grid.ofRows
private theorem box27686_8_gram949_run0_eq : (box27686_8_gram935_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1)) = box27686_8_gram949_run0 := by decide +kernel

private theorem box27686_8_gram949_run : box27686_8_gram935_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1) = box27686_8_gram949_run0 :=
  box27686_8_gram949_run0_eq

private def box27686_8_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram949_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram949_left : Option (Grid 12) := box27686_8_gram949_leftRows.map Grid.ofRows
private theorem box27686_8_gram949_left_eq : splitChild? row27686Orientation.signs box27686_8_gram949_run0 0 0 3 7 (97007395969161) false = box27686_8_gram949_left := by decide +kernel

private def box27686_8_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram949_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram949_right : Option (Grid 12) := box27686_8_gram949_rightRows.map Grid.ofRows
private theorem box27686_8_gram949_right_eq : splitChild? row27686Orientation.signs box27686_8_gram949_run0 0 0 3 7 (97007395969161) true = box27686_8_gram949_right := by decide +kernel

private def box27686_8_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram949_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_8_gram950_run0 : Option (Grid 12) := box27686_8_gram950_run0Rows.map Grid.ofRows
private theorem box27686_8_gram950_run0_eq : (box27686_8_gram949_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_8_gram950_run0 := by decide +kernel

private theorem box27686_8_gram950_run : box27686_8_gram949_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_8_gram950_run0 :=
  box27686_8_gram950_run0_eq

private def box27686_8_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram950_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram950_left : Option (Grid 12) := box27686_8_gram950_leftRows.map Grid.ofRows
private theorem box27686_8_gram950_left_eq : splitChild? row27686Orientation.signs box27686_8_gram950_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram950_left := by decide +kernel

private def box27686_8_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram950_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram950_right : Option (Grid 12) := box27686_8_gram950_rightRows.map Grid.ofRows
private theorem box27686_8_gram950_right_eq : splitChild? row27686Orientation.signs box27686_8_gram950_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram950_right := by decide +kernel

private def box27686_8_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram950_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a671967186717621984086b9967561758493954391439671957176219840974043a761a5914376a2a372a62184a061a54031a6212130a2738273a37254715371a27197313270213084a732a787a3a273a0738073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram951_run0 : Option (Grid 12) := box27686_8_gram951_run0Rows.map Grid.ofRows
private theorem box27686_8_gram951_run0_eq : (box27686_8_gram950_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a671967186717621984086b9967561758493954391439671957176219840974043a761a5914376a2a372a62184a061a54031a6212130a2738273a37254715371a27197313270213084a732a787a3a273a0738073a07275a1a471a37143717031)) = box27686_8_gram951_run0 := by decide +kernel

private def box27686_8_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram951_run0.bind (run row27686Orientation.signs 24 0xa283a273a382826186b996b898b661a5a671967186717621984086b99675617584939543914396719571762198409740))).map Grid.toRows)
private def box27686_8_gram951_run32 : Option (Grid 12) := box27686_8_gram951_run32Rows.map Grid.ofRows
private theorem box27686_8_gram951_run32_eq : (box27686_8_gram951_run0.bind (run row27686Orientation.signs 24 0xa283a273a382826186b996b898b661a5a671967186717621984086b99675617584939543914396719571762198409740)) = box27686_8_gram951_run32 := by decide +kernel

private theorem box27686_8_gram951_run : box27686_8_gram950_left.bind (run row27686Orientation.signs 56 0xa283a273a382826186b996b898b661a5a671967186717621984086b9967561758493954391439671957176219840974043a761a5914376a2a372a62184a061a54031a6212130a2738273a37254715371a27197313270213084a732a787a3a273a0738073a07275a1a471a37143717031) = box27686_8_gram951_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa283a273a382826186b996b898b661a5a671967186717621984086b9967561758493954391439671957176219840974043a761a5914376a2a372a62184a061a54031a6212130a2738273a37254715371a27197313270213084a732a787a3a273a0738073a07275a1a471a37143717031 box27686_8_gram951_run0_eq (box27686_8_gram951_run32_eq)

def box27686_8_gram951 : Tree 12 := .close 56 0xa283a273a382826186b996b898b661a5a671967186717621984086b9967561758493954391439671957176219840974043a761a5914376a2a372a62184a061a54031a6212130a2738273a37254715371a27197313270213084a732a787a3a273a0738073a07275a1a471a37143717031
private theorem box27686_8_gram951_checked : box27686_8_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram950_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram951_run (by decide +kernel)

private def box27686_8_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram950_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031))).map Grid.toRows)
private def box27686_8_gram952_run0 : Option (Grid 12) := box27686_8_gram952_run0Rows.map Grid.ofRows
private theorem box27686_8_gram952_run0_eq : (box27686_8_gram950_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031)) = box27686_8_gram952_run0 := by decide +kernel

private theorem box27686_8_gram952_run : box27686_8_gram950_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031) = box27686_8_gram952_run0 :=
  box27686_8_gram952_run0_eq

def box27686_8_gram952 : Tree 12 := .close 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031
private theorem box27686_8_gram952_checked : box27686_8_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram950_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram952_run (by decide +kernel)

def box27686_8_gram950 : Tree 12 := .split 1 0x3270 1 7 (-53069703326374) box27686_8_gram951 box27686_8_gram952
private theorem box27686_8_gram950_checked : box27686_8_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram949_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram950_run box27686_8_gram950_left_eq box27686_8_gram950_right_eq box27686_8_gram951_checked box27686_8_gram952_checked

private def box27686_8_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram949_right.bind (run row27686Orientation.signs 7 0x2130a051327032a7a273a3717031))).map Grid.toRows)
private def box27686_8_gram953_run0 : Option (Grid 12) := box27686_8_gram953_run0Rows.map Grid.ofRows
private theorem box27686_8_gram953_run0_eq : (box27686_8_gram949_right.bind (run row27686Orientation.signs 7 0x2130a051327032a7a273a3717031)) = box27686_8_gram953_run0 := by decide +kernel

private theorem box27686_8_gram953_run : box27686_8_gram949_right.bind (run row27686Orientation.signs 7 0x2130a051327032a7a273a3717031) = box27686_8_gram953_run0 :=
  box27686_8_gram953_run0_eq

private def box27686_8_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram953_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram953_left : Option (Grid 12) := box27686_8_gram953_leftRows.map Grid.ofRows
private theorem box27686_8_gram953_left_eq : splitChild? row27686Orientation.signs box27686_8_gram953_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram953_left := by decide +kernel

private def box27686_8_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram953_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram953_right : Option (Grid 12) := box27686_8_gram953_rightRows.map Grid.ofRows
private theorem box27686_8_gram953_right_eq : splitChild? row27686Orientation.signs box27686_8_gram953_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram953_right := by decide +kernel

private def box27686_8_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram953_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a576a2a37295715471a2714271a4515431423150314031a62184a03270213084a732a787a3a07380739143a471a37153714371a2717051973175317031))).map Grid.toRows)
private def box27686_8_gram954_run0 : Option (Grid 12) := box27686_8_gram954_run0Rows.map Grid.ofRows
private theorem box27686_8_gram954_run0_eq : (box27686_8_gram953_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a576a2a37295715471a2714271a4515431423150314031a62184a03270213084a732a787a3a07380739143a471a37153714371a2717051973175317031)) = box27686_8_gram954_run0 := by decide +kernel

private def box27686_8_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram954_run0.bind (run row27686Orientation.signs 18 0xa382a372a2718271826182302130321086b996756175217487a376219840974095402130))).map Grid.toRows)
private def box27686_8_gram954_run32 : Option (Grid 12) := box27686_8_gram954_run32Rows.map Grid.ofRows
private theorem box27686_8_gram954_run32_eq : (box27686_8_gram954_run0.bind (run row27686Orientation.signs 18 0xa382a372a2718271826182302130321086b996756175217487a376219840974095402130)) = box27686_8_gram954_run32 := by decide +kernel

private theorem box27686_8_gram954_run : box27686_8_gram953_left.bind (run row27686Orientation.signs 50 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a576a2a37295715471a2714271a4515431423150314031a62184a03270213084a732a787a3a07380739143a471a37153714371a2717051973175317031) = box27686_8_gram954_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a576a2a37295715471a2714271a4515431423150314031a62184a03270213084a732a787a3a07380739143a471a37153714371a2717051973175317031 box27686_8_gram954_run0_eq (box27686_8_gram954_run32_eq)

def box27686_8_gram954 : Tree 12 := .close 50 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a576a2a37295715471a2714271a4515431423150314031a62184a03270213084a732a787a3a07380739143a471a37153714371a2717051973175317031
private theorem box27686_8_gram954_checked : box27686_8_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram953_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram954_run (by decide +kernel)

private def box27686_8_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram953_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_8_gram955_run0 : Option (Grid 12) := box27686_8_gram955_run0Rows.map Grid.ofRows
private theorem box27686_8_gram955_run0_eq : (box27686_8_gram953_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271)) = box27686_8_gram955_run0 := by decide +kernel

private theorem box27686_8_gram955_run : box27686_8_gram953_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271) = box27686_8_gram955_run0 :=
  box27686_8_gram955_run0_eq

def box27686_8_gram955 : Tree 12 := .close 11 0x724142312130321042a732a721a7a471a3714371a271
private theorem box27686_8_gram955_checked : box27686_8_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram953_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram955_run (by decide +kernel)

def box27686_8_gram953 : Tree 12 := .split 7 0x2130a051327032a7a273a3717031 1 7 (-53069703326374) box27686_8_gram954 box27686_8_gram955
private theorem box27686_8_gram953_checked : box27686_8_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram949_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram953_run box27686_8_gram953_left_eq box27686_8_gram953_right_eq box27686_8_gram954_checked box27686_8_gram955_checked

def box27686_8_gram949 : Tree 12 := .split 4 0x705161a5507375a1 3 7 (97007395969161) box27686_8_gram950 box27686_8_gram953
private theorem box27686_8_gram949_checked : box27686_8_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram935_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram949_run box27686_8_gram949_left_eq box27686_8_gram949_right_eq box27686_8_gram950_checked box27686_8_gram953_checked

def box27686_8_gram935 : Tree 12 := .split 3 0x954154717031 1 10 (135120817922785) box27686_8_gram936 box27686_8_gram949
theorem box27686_8_gram935_checked : box27686_8_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram934_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram935_run box27686_8_gram935_left_eq box27686_8_gram935_right_eq box27686_8_gram936_checked box27686_8_gram949_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
