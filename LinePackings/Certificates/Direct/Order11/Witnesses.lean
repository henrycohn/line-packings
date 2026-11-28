module

public import LinePackings.Certificates.Direct.Indices
public import LinePackings.Certificates.Direct.Order11.Part00
public import LinePackings.Certificates.Direct.Order11.Part01
public import LinePackings.Certificates.Direct.Order11.Part02
public import LinePackings.Certificates.Direct.Order11.Part03
public import LinePackings.Certificates.Direct.Order11.Part04
public import LinePackings.Certificates.Direct.Order11.Part05
public import LinePackings.Certificates.Direct.Order11.Part06
public import LinePackings.Certificates.Direct.Order11.Part07
public import LinePackings.Certificates.Direct.Order11.Part08
public import LinePackings.Certificates.Direct.Order11.Part09
public import LinePackings.Certificates.Direct.Order11.Part10
public import LinePackings.Certificates.Direct.Order11.Part11
public import LinePackings.Certificates.Direct.Order11.Part12
public import LinePackings.Certificates.Direct.Order11.Part13
public import LinePackings.Certificates.Direct.Order11.Part14
public import LinePackings.Certificates.Direct.Order11.Part15
public import LinePackings.Certificates.Direct.Order11.Part16
public import LinePackings.Certificates.Direct.Order11.Part17
public import LinePackings.Certificates.Direct.Order11.Part18

/-! # All direct signed subgraph witnesses for 11 lines

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order11

open Census.PackedDisk

def batches : Array (Batch bank 11 tab11) := #[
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
  batch104, batch105, batch106, batch107, batch108, batch109, batch110, batch111,
  batch112, batch113, batch114, batch115, batch116, batch117, batch118, batch119,
  batch120, batch121, batch122, batch123, batch124, batch125, batch126, batch127,
  batch128, batch129, batch130, batch131, batch132, batch133, batch134, batch135,
  batch136, batch137, batch138, batch139, batch140, batch141, batch142, batch143,
  batch144, batch145, batch146, batch147, batch148, batch149, batch150, batch151,
  batch152, batch153, batch154, batch155, batch156, batch157, batch158, batch159,
  batch160, batch161, batch162, batch163, batch164, batch165, batch166, batch167,
  batch168, batch169, batch170, batch171, batch172, batch173, batch174, batch175,
  batch176, batch177, batch178, batch179, batch180, batch181, batch182, batch183,
  batch184, batch185, batch186, batch187, batch188, batch189, batch190, batch191,
  batch192, batch193, batch194, batch195, batch196, batch197, batch198, batch199,
  batch200, batch201, batch202, batch203, batch204, batch205, batch206, batch207,
  batch208, batch209, batch210, batch211, batch212, batch213, batch214, batch215,
  batch216, batch217, batch218, batch219, batch220, batch221, batch222, batch223,
  batch224, batch225, batch226, batch227, batch228, batch229, batch230, batch231,
  batch232, batch233, batch234, batch235, batch236, batch237, batch238, batch239,
  batch240, batch241, batch242, batch243, batch244, batch245, batch246, batch247,
  batch248, batch249, batch250, batch251, batch252, batch253, batch254, batch255,
  batch256, batch257, batch258, batch259, batch260, batch261, batch262, batch263,
  batch264, batch265, batch266, batch267, batch268, batch269, batch270, batch271,
  batch272, batch273, batch274, batch275, batch276, batch277, batch278, batch279,
  batch280, batch281, batch282, batch283, batch284, batch285, batch286, batch287,
  batch288, batch289, batch290, batch291]

def indices : List ℕ := coveredIndices batches ntab11

theorem mem_indices_iff {i : ℕ} : i ∈ indices ↔ i < ntab11 ∧ covered batches i = true :=
  mem_coveredIndices_iff batches

theorem coverage_count : ((List.range ntab11).countP (covered batches)) = 6989 :=
  (length_coveredIndices batches ntab11).symm.trans (by decide +kernel)

end LinePackings.DirectSubgraphs.Order11
