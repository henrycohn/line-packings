module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds

/-! # Gram checks for row 21998 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram3_left.bind (run row21998Orientation.signs 4 0x8496946090838130))).map Grid.toRows)
private def box21998_9_gram4_run0 : Option (Grid 12) := box21998_9_gram4_run0Rows.map Grid.ofRows
private theorem box21998_9_gram4_run0_eq : (box21998_9_gram3_left.bind (run row21998Orientation.signs 4 0x8496946090838130)) = box21998_9_gram4_run0 := by decide +kernel

private theorem box21998_9_gram4_run : box21998_9_gram3_left.bind (run row21998Orientation.signs 4 0x8496946090838130) = box21998_9_gram4_run0 :=
  box21998_9_gram4_run0_eq

private def box21998_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram4_run0 0 0 2 8 (68033964760670) false).map Grid.toRows)
private def box21998_9_gram4_left : Option (Grid 12) := box21998_9_gram4_leftRows.map Grid.ofRows
private theorem box21998_9_gram4_left_eq : splitChild? row21998Orientation.signs box21998_9_gram4_run0 0 0 2 8 (68033964760670) false = box21998_9_gram4_left := by decide +kernel

private def box21998_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram4_run0 0 0 2 8 (68033964760670) true).map Grid.toRows)
private def box21998_9_gram4_right : Option (Grid 12) := box21998_9_gram4_rightRows.map Grid.ofRows
private theorem box21998_9_gram4_right_eq : splitChild? row21998Orientation.signs box21998_9_gram4_run0 0 0 2 8 (68033964760670) true = box21998_9_gram4_right := by decide +kernel

private def box21998_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram4_left.bind (run row21998Orientation.signs 3 0xb051b198b832))).map Grid.toRows)
private def box21998_9_gram5_run0 : Option (Grid 12) := box21998_9_gram5_run0Rows.map Grid.ofRows
private theorem box21998_9_gram5_run0_eq : (box21998_9_gram4_left.bind (run row21998Orientation.signs 3 0xb051b198b832)) = box21998_9_gram5_run0 := by decide +kernel

private theorem box21998_9_gram5_run : box21998_9_gram4_left.bind (run row21998Orientation.signs 3 0xb051b198b832) = box21998_9_gram5_run0 :=
  box21998_9_gram5_run0_eq

private def box21998_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram5_run0 0 0 0 8 (140016987361936) false).map Grid.toRows)
private def box21998_9_gram5_left : Option (Grid 12) := box21998_9_gram5_leftRows.map Grid.ofRows
private theorem box21998_9_gram5_left_eq : splitChild? row21998Orientation.signs box21998_9_gram5_run0 0 0 0 8 (140016987361936) false = box21998_9_gram5_left := by decide +kernel

private def box21998_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram5_run0 0 0 0 8 (140016987361936) true).map Grid.toRows)
private def box21998_9_gram5_right : Option (Grid 12) := box21998_9_gram5_rightRows.map Grid.ofRows
private theorem box21998_9_gram5_right_eq : splitChild? row21998Orientation.signs box21998_9_gram5_run0 0 0 0 8 (140016987361936) true = box21998_9_gram5_right := by decide +kernel

private def box21998_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram5_left.bind (run row21998Orientation.signs 32 0x51b0b190b150b0515021b1902180b12082b6b2532153b682b0515321b690b390b1203210b198b2532153b832b051532186909130b1203210b198b0989083b253215332515321918021808130))).map Grid.toRows)
private def box21998_9_gram6_run0 : Option (Grid 12) := box21998_9_gram6_run0Rows.map Grid.ofRows
private theorem box21998_9_gram6_run0_eq : (box21998_9_gram5_left.bind (run row21998Orientation.signs 32 0x51b0b190b150b0515021b1902180b12082b6b2532153b682b0515321b690b390b1203210b198b2532153b832b051532186909130b1203210b198b0989083b253215332515321918021808130)) = box21998_9_gram6_run0 := by decide +kernel

private def box21998_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram6_run0.bind (run row21998Orientation.signs 6 0x51b0b190b150b0515021b190))).map Grid.toRows)
private def box21998_9_gram6_run32 : Option (Grid 12) := box21998_9_gram6_run32Rows.map Grid.ofRows
private theorem box21998_9_gram6_run32_eq : (box21998_9_gram6_run0.bind (run row21998Orientation.signs 6 0x51b0b190b150b0515021b190)) = box21998_9_gram6_run32 := by decide +kernel

private theorem box21998_9_gram6_run : box21998_9_gram5_left.bind (run row21998Orientation.signs 38 0x51b0b190b150b0515021b1902180b12082b6b2532153b682b0515321b690b390b1203210b198b2532153b832b051532186909130b1203210b198b0989083b253215332515321918021808130) = box21998_9_gram6_run32 :=
  run_from_eq row21998Orientation.signs 32 6 0x51b0b190b150b0515021b1902180b12082b6b2532153b682b0515321b690b390b1203210b198b2532153b832b051532186909130b1203210b198b0989083b253215332515321918021808130 box21998_9_gram6_run0_eq (box21998_9_gram6_run32_eq)

def box21998_9_gram6 : Tree 12 := .close 38 0x51b0b190b150b0515021b1902180b12082b6b2532153b682b0515321b690b390b1203210b198b2532153b832b051532186909130b1203210b198b0989083b253215332515321918021808130
private theorem box21998_9_gram6_checked : box21998_9_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram6_run (by decide +kernel)

private def box21998_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram5_right.bind (run row21998Orientation.signs 32 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b73240919781b051b490719094607398b198b182b83240919781b0518690719061909780946091302130b198b09397839083b25321537382b1827082b832328091808130))).map Grid.toRows)
private def box21998_9_gram7_run0 : Option (Grid 12) := box21998_9_gram7_run0Rows.map Grid.ofRows
private theorem box21998_9_gram7_run0_eq : (box21998_9_gram5_right.bind (run row21998Orientation.signs 32 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b73240919781b051b490719094607398b198b182b83240919781b0518690719061909780946091302130b198b09397839083b25321537382b1827082b832328091808130)) = box21998_9_gram7_run0 := by decide +kernel

private def box21998_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram7_run0.bind (run row21998Orientation.signs 32 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b7324091))).map Grid.toRows)
private def box21998_9_gram7_run32 : Option (Grid 12) := box21998_9_gram7_run32Rows.map Grid.ofRows
private theorem box21998_9_gram7_run32_eq : (box21998_9_gram7_run0.bind (run row21998Orientation.signs 32 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b7324091)) = box21998_9_gram7_run32 := by decide +kernel

private def box21998_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram7_run32.bind (run row21998Orientation.signs 32 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7))).map Grid.toRows)
private def box21998_9_gram7_run64 : Option (Grid 12) := box21998_9_gram7_run64Rows.map Grid.ofRows
private theorem box21998_9_gram7_run64_eq : (box21998_9_gram7_run32.bind (run row21998Orientation.signs 32 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7)) = box21998_9_gram7_run64 := by decide +kernel

private def box21998_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram7_run64.bind (run row21998Orientation.signs 26 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a471947094))).map Grid.toRows)
private def box21998_9_gram7_run96 : Option (Grid 12) := box21998_9_gram7_run96Rows.map Grid.ofRows
private theorem box21998_9_gram7_run96_eq : (box21998_9_gram7_run64.bind (run row21998Orientation.signs 26 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a471947094)) = box21998_9_gram7_run96 := by decide +kernel

private theorem box21998_9_gram7_run : box21998_9_gram5_right.bind (run row21998Orientation.signs 122 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b73240919781b051b490719094607398b198b182b83240919781b0518690719061909780946091302130b198b09397839083b25321537382b1827082b832328091808130) = box21998_9_gram7_run96 :=
  run_from_eq row21998Orientation.signs 32 90 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b73240919781b051b490719094607398b198b182b83240919781b0518690719061909780946091302130b198b09397839083b25321537382b1827082b832328091808130 box21998_9_gram7_run0_eq (run_from_eq row21998Orientation.signs 32 58 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b7324091 box21998_9_gram7_run32_eq (run_from_eq row21998Orientation.signs 32 26 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7 box21998_9_gram7_run64_eq (box21998_9_gram7_run96_eq)))

def box21998_9_gram7 : Tree 12 := .close 122 0x7490946074bab48260727642b73276917091409197819481738142b0849071909480946074ba7398b4a784a74286b7a4719470946184b732978194817381a841b490849074907190948074ba7398b4a784a7a897a187b7a471947094a974b732409197817381b49074907190946074ba7398b4a7a897b7a471947094b73240919781b49074907190946074ba73987194b73240919781b490946074ba73987194b73240919781b4907190946074ba7398b73240919781b051b490719094607398b198b182b83240919781b0518690719061909780946091302130b198b09397839083b25321537382b1827082b832328091808130
private theorem box21998_9_gram7_checked : box21998_9_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram7_run (by decide +kernel)

def box21998_9_gram5 : Tree 12 := .split 3 0xb051b198b832 0 8 (140016987361936) box21998_9_gram6 box21998_9_gram7
private theorem box21998_9_gram5_checked : box21998_9_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram5_run box21998_9_gram5_left_eq box21998_9_gram5_right_eq box21998_9_gram6_checked box21998_9_gram7_checked

private def box21998_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram4_right.bind (run row21998Orientation.signs 8 0x9783b25321537382b832321071522180))).map Grid.toRows)
private def box21998_9_gram8_run0 : Option (Grid 12) := box21998_9_gram8_run0Rows.map Grid.ofRows
private theorem box21998_9_gram8_run0_eq : (box21998_9_gram4_right.bind (run row21998Orientation.signs 8 0x9783b25321537382b832321071522180)) = box21998_9_gram8_run0 := by decide +kernel

private theorem box21998_9_gram8_run : box21998_9_gram4_right.bind (run row21998Orientation.signs 8 0x9783b25321537382b832321071522180) = box21998_9_gram8_run0 :=
  box21998_9_gram8_run0_eq

private def box21998_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram8_run0 0 0 0 8 (140016987361936) false).map Grid.toRows)
private def box21998_9_gram8_left : Option (Grid 12) := box21998_9_gram8_leftRows.map Grid.ofRows
private theorem box21998_9_gram8_left_eq : splitChild? row21998Orientation.signs box21998_9_gram8_run0 0 0 0 8 (140016987361936) false = box21998_9_gram8_left := by decide +kernel

private def box21998_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram8_run0 0 0 0 8 (140016987361936) true).map Grid.toRows)
private def box21998_9_gram8_right : Option (Grid 12) := box21998_9_gram8_rightRows.map Grid.ofRows
private theorem box21998_9_gram8_right_eq : splitChild? row21998Orientation.signs box21998_9_gram8_run0 0 0 0 8 (140016987361936) true = box21998_9_gram8_right := by decide +kernel

private def box21998_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram8_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_9_gram9_run0 : Option (Grid 12) := box21998_9_gram9_run0Rows.map Grid.ofRows
private theorem box21998_9_gram9_run0_eq : (box21998_9_gram8_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_9_gram9_run0 := by decide +kernel

private theorem box21998_9_gram9_run : box21998_9_gram8_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_9_gram9_run0 :=
  box21998_9_gram9_run0_eq

def box21998_9_gram9 : Tree 12 := .close 2 0x50212180
private theorem box21998_9_gram9_checked : box21998_9_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram9_run (by decide +kernel)

private def box21998_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram8_right.bind (run row21998Orientation.signs 32 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490946032107398b19873857185b2532153b132439140919781b0519460913085103210b1987185b0939083b253215371827082b132853185215321918021808130))).map Grid.toRows)
private def box21998_9_gram10_run0 : Option (Grid 12) := box21998_9_gram10_run0Rows.map Grid.ofRows
private theorem box21998_9_gram10_run0_eq : (box21998_9_gram8_right.bind (run row21998Orientation.signs 32 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490946032107398b19873857185b2532153b132439140919781b0519460913085103210b1987185b0939083b253215371827082b132853185215321918021808130)) = box21998_9_gram10_run0 := by decide +kernel

private def box21998_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram10_run0.bind (run row21998Orientation.signs 32 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490))).map Grid.toRows)
private def box21998_9_gram10_run32 : Option (Grid 12) := box21998_9_gram10_run32Rows.map Grid.ofRows
private theorem box21998_9_gram10_run32_eq : (box21998_9_gram10_run0.bind (run row21998Orientation.signs 32 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490)) = box21998_9_gram10_run32 := by decide +kernel

private def box21998_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram10_run32.bind (run row21998Orientation.signs 11 0x8074708284727091409197818271423142b0b4908490))).map Grid.toRows)
private def box21998_9_gram10_run64 : Option (Grid 12) := box21998_9_gram10_run64Rows.map Grid.ofRows
private theorem box21998_9_gram10_run64_eq : (box21998_9_gram10_run32.bind (run row21998Orientation.signs 11 0x8074708284727091409197818271423142b0b4908490)) = box21998_9_gram10_run64 := by decide +kernel

private theorem box21998_9_gram10_run : box21998_9_gram8_right.bind (run row21998Orientation.signs 75 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490946032107398b19873857185b2532153b132439140919781b0519460913085103210b1987185b0939083b253215371827082b132853185215321918021808130) = box21998_9_gram10_run64 :=
  run_from_eq row21998Orientation.signs 32 43 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490946032107398b19873857185b2532153b132439140919781b0519460913085103210b1987185b0939083b253215371827082b132853185215321918021808130 box21998_9_gram10_run0_eq (run_from_eq row21998Orientation.signs 32 11 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490 box21998_9_gram10_run32_eq (box21998_9_gram10_run64_eq))

def box21998_9_gram10 : Tree 12 := .close 75 0x8074708284727091409197818271423142b0b4908490749043909470946074bab4a7b7a471947094b25321537182b7324091b051b49074909460321074ba7398b198b2532153b732b13240919781b0515321b890b490946032107398b19873857185b2532153b132439140919781b0519460913085103210b1987185b0939083b253215371827082b132853185215321918021808130
private theorem box21998_9_gram10_checked : box21998_9_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram10_run (by decide +kernel)

def box21998_9_gram8 : Tree 12 := .split 8 0x9783b25321537382b832321071522180 0 8 (140016987361936) box21998_9_gram9 box21998_9_gram10
private theorem box21998_9_gram8_checked : box21998_9_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram8_run box21998_9_gram8_left_eq box21998_9_gram8_right_eq box21998_9_gram9_checked box21998_9_gram10_checked

def box21998_9_gram4 : Tree 12 := .split 4 0x8496946090838130 2 8 (68033964760670) box21998_9_gram5 box21998_9_gram8
theorem box21998_9_gram4_checked : box21998_9_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram4_run box21998_9_gram4_left_eq box21998_9_gram4_right_eq box21998_9_gram5_checked box21998_9_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
