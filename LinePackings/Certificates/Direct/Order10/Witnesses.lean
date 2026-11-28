module

public import LinePackings.Certificates.Direct.Order10.Part00
public import LinePackings.Certificates.Direct.Order10.Part01
public import LinePackings.Certificates.Direct.Order10.Part02
public import LinePackings.Certificates.Direct.Order10.Part03
public import LinePackings.Certificates.Direct.Order10.Part04
public import LinePackings.Certificates.Direct.Order10.Part05
public import LinePackings.Certificates.Direct.Order10.Part06

/-! # All direct signed subgraph witnesses for 10 lines

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order10

open Census.PackedDisk

def batches : Array (Batch bank 10 tab10) := #[
  batch0, batch1, batch2, batch3, batch4, batch5, batch6, batch7,
  batch8, batch9, batch10, batch11, batch12, batch13, batch14, batch15,
  batch16, batch17, batch18, batch19, batch20, batch21, batch22, batch23,
  batch24, batch25, batch26, batch27, batch28, batch29, batch30, batch31,
  batch32, batch33, batch34, batch35, batch36, batch37, batch38, batch39,
  batch40, batch41, batch42, batch43, batch44, batch45, batch46, batch47,
  batch48, batch49, batch50, batch51, batch52, batch53, batch54, batch55,
  batch56, batch57, batch58, batch59, batch60, batch61, batch62, batch63,
  batch64, batch65, batch66, batch67, batch68, batch69, batch70, batch71,
  batch72, batch73, batch74, batch75, batch76, batch77, batch78, batch79,
  batch80, batch81, batch82, batch83, batch84, batch85, batch86, batch87,
  batch88, batch89, batch90, batch91, batch92, batch93, batch94, batch95,
  batch96, batch97, batch98, batch99, batch100, batch101, batch102, batch103,
  batch104, batch105]

theorem coverage_count : ((List.range ntab10).countP (covered batches)) = 6013 := by
  decide +kernel

end LinePackings.DirectSubgraphs.Order10
