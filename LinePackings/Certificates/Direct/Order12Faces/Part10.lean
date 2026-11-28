module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case16040 : FaceCase 12 Order12.bounds tab12 where
  index := 16040
  code := ⟨"12 bcd,ade,afgh,ahib,bjklf,cel,clh,cgJd,dKL,eHk,ejIl,ekIgf",12,0x485401804008100004041400411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449edbc0c28,0x3c6cc74d238,0x659444,0x39843,0x5dda54,0x35e53,0x10acdc65,0xf952275,0x52483,0x5a883,0x2ac83,0x5d693,0x4ea93,0x56e93,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨8, [18, 20, 22, 10, 2], 3⟩,
    .sector ⟨18, [8, 15, 20], 1⟩,
    .sector ⟨18, [15, 20, 8], 1⟩,
    .sector ⟨20, [18, 17, 22, 8], 1⟩,
    .sector ⟨22, [8, 20, 17, 12, 10], 3⟩,
    .sector ⟨22, [17, 12, 10, 8, 20], 1⟩,
    .sector ⟨22, [17, 12, 10, 8, 20], 2⟩,
    .fan ⟨20,22,8,18⟩,
    .fan ⟨22,8,20,17⟩,
    .fan ⟨22,10,8,20⟩]
  tree := .box (.close 8 0x87a5a7958795a78598b485b495a48764)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16046 : FaceCase 12 Order12.bounds tab12 where
  index := 16046
  code := ⟨"12 bcd,ade,afgh,ahib,bjklf,celg,cflh,cgJd,dKL,eHk,ejIl,ekIgf",12,0x485401804008100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449edbc0c28,0x3c6cc74d238,0x31443,0x39843,0x2da53,0x35e53,0x10acdc65,0xf952275,0x52483,0x5a883,0x2ac83,0x5d693,0x4ea93,0x56e93,0x32ca3,0x5dab3,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 2⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 3⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩,
    .sector ⟨12, [22, 14, 4, 10], 1⟩,
    .sector ⟨18, [15, 20, 8], 1⟩,
    .fan ⟨8,20,22,10⟩,
    .fan ⟨12,4,10,22⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 3 0xa17571b2b752)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16100 : FaceCase 12 Order12.bounds tab12 where
  index := 16100
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,cJg,cfEKh,cgd,dKL,dLF,eGIl,ekIJ",12,0x680400884000840004041418401004145,[0x1153b20407,0x338804,0x8c03,0x1c613,0xd3792ca17,0x2bce14,0x10d5c8c26,0xf3531236,0x31443,0x39843,0x2da53,0x35e53,0x10ab1c65,0x95e064,0xf6d2275,0x8da674,0x51a83,0x5a883,0x32a93,0x56e93,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [4, 19, 12], 1⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 2⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 3⟩,
    .sector ⟨12, [10, 9, 21, 14, 4], 1⟩,
    .sector ⟨12, [9, 21, 14, 4, 10], 2⟩,
    .sector ⟨22, [8, 20, 17, 19], 3⟩,
    .sector ⟨22, [20, 17, 19, 8], 2⟩,
    .fan ⟨22,8,20,17⟩]
  tree := .box (.close 7 0x21942174925494a2748194719241)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16101 : FaceCase 12 Order12.bounds tab12 where
  index := 16101
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,cJg,cfEKh,cgd,dKLj,diLF,eGI,eIJ",12,0x280400884010840004041418401004145,[0x1153b20407,0x338804,0x8c03,0x1c613,0xd3792ca17,0x2bce14,0x10d5c8c26,0xf3531236,0x31443,0x39843,0x2da53,0x35e53,0x10ab1c65,0x4a063,0xf6d2275,0x46673,0x51a83,0xb46884,0x32a93,0xac2e94,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [4, 19, 12], 1⟩,
    .sector ⟨10, [19, 12, 4], 1⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 2⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 3⟩,
    .sector ⟨12, [10, 9, 21, 14, 4], 1⟩,
    .sector ⟨16, [21, 23, 18, 6], 2⟩,
    .sector ⟨22, [8, 17, 19], 2⟩]
  tree := .box (.close 6 0x21656194519494a294719241)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16102 : FaceCase 12 Order12.bounds tab12 where
  index := 16102
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,cJg,cfEKh,cgd,dKLj,diLF,eGIl,ekIJ",12,0x680400884010840004041418401004145,[0x1153b20407,0x338804,0x8c03,0x1c613,0xd3792ca17,0x2bce14,0x10d5c8c26,0xf3531236,0x31443,0x39843,0x2da53,0x35e53,0x10ab1c65,0x4a063,0xf6d2275,0x46673,0x51a83,0x5a883,0x32a93,0x56e93,0x5eb03,0x4af03,0x5a713,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [4, 19, 12], 1⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 2⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 3⟩,
    .sector ⟨12, [10, 9, 21, 14, 4], 1⟩,
    .sector ⟨22, [8, 20, 17, 19], 3⟩,
    .fan ⟨22,20,17,19⟩]
  tree := .box (.close 3 0x905494a29241)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16103 : FaceCase 12 Order12.bounds tab12 where
  index := 16103
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,cJg,cfEKh,cgd,dKj,diLF,eGIl,ekJ",12,0x600400884010840004041418401004145,[0x1153b20407,0x338804,0x8c03,0x1c613,0xd3792ca17,0x2bce14,0x10d5c8c26,0xf3531236,0x31443,0x39843,0x2da53,0x35e53,0x10ab1c65,0x4a063,0xf6d2275,0x46673,0x51a83,0x5a883,0x32a93,0x56e93,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨12, [4, 10, 9, 21, 14], 2⟩,
    .sector ⟨12, [10, 9, 21, 14, 4], 1⟩,
    .sector ⟨12, [9, 21, 14, 4, 10], 2⟩,
    .sector ⟨20, [8, 13, 17, 22], 2⟩,
    .sector ⟨22, [8, 20, 19], 2⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 8 0x94504098509794755094407274819471)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16163 : FaceCase 12 Order12.bounds tab12 where
  index := 16163
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,clJ,cEKh,cgd,dKL,dLF,eGIl,ekIJf",12,0x681400884000840004041408401004145,[0x8ab20406,0x338804,0x8c03,0x1c613,0x69baca16,0x2bce14,0x21a55c8c27,0x1e6a231237,0x39843,0x35e53,0x10ab1c65,0x95e064,0xf6d2275,0x8da674,0x51a83,0x5a883,0x32a93,0x56e93,0x4eca3,0x5e4b3,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨12, [9, 21, 14, 4], 2⟩,
    .sector ⟨22, [8, 20, 17, 19, 10], 3⟩,
    .fan ⟨20,22,8,13⟩,
    .fan ⟨22,8,20,17⟩]
  tree := .box (.close 6 0x948797b5b7958794b784b764)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16166 : FaceCase 12 Order12.bounds tab12 where
  index := 16166
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,clJ,cEKh,cgd,dKLj,diLF,eGI,eIJf",12,0x281400884010840004041408401004145,[0x8ab20406,0x338804,0x8c03,0x1c613,0x69baca16,0x2bce14,0x21a55c8c27,0x1e6a231237,0x39843,0x35e53,0x10ab1c65,0x4a063,0xf6d2275,0x46673,0x51a83,0xb46884,0x32a93,0xac2e94,0x4eca3,0x5e4b3,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨12, [4, 9, 21, 14], 1⟩,
    .sector ⟨12, [9, 21, 14, 4], 2⟩,
    .sector ⟨22, [8, 17, 19, 10], 2⟩,
    .sector ⟨22, [8, 17, 19, 10], 3⟩,
    .fan ⟨22,17,19,10⟩]
  tree := .box (.close 4 0x8175514251985497)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16167 : FaceCase 12 Order12.bounds tab12 where
  index := 16167
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,clJ,cEKh,cgd,dKLj,diLF,eGIl,ekIJf",12,0x681400884010840004041408401004145,[0x8ab20406,0x338804,0x8c03,0x1c613,0x69baca16,0x2bce14,0x21a55c8c27,0x1e6a231237,0x39843,0x35e53,0x10ab1c65,0x4a063,0xf6d2275,0x46673,0x51a83,0x5a883,0x32a93,0x56e93,0x4eca3,0x5e4b3,0x5eb03,0x4af03,0x5a713,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨12, [4, 9, 21, 14], 1⟩,
    .sector ⟨12, [9, 21, 14, 4], 2⟩,
    .sector ⟨18, [6, 16, 23, 11], 3⟩,
    .sector ⟨22, [8, 20, 17, 19, 10], 4⟩,
    .fan ⟨18,16,23,11⟩,
    .fan ⟨20,17,22,8⟩]
  tree := .box (.close 6 0x718571848174517351428741)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16169 : FaceCase 12 Order12.bounds tab12 where
  index := 16169
  code := ⟨"12 bcd,ade,afgh,ahijb,bGkl,clJ,cEKh,cgd,dKj,diLF,eGIl,ekJf",12,0x601400884010840004041408401004145,[0x8ab20406,0x338804,0x8c03,0x1c613,0x69baca16,0x2bce14,0x21a55c8c27,0x1e6a231237,0x39843,0x35e53,0x10ab1c65,0x4a063,0xf6d2275,0x46673,0x51a83,0x5a883,0x32a93,0x56e93,0x4eca3,0x5e4b3,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 2⟩,
    .sector ⟨10, [4, 22, 19], 2⟩,
    .sector ⟨12, [4, 9, 21, 14], 1⟩,
    .sector ⟨12, [9, 21, 14, 4], 2⟩,
    .sector ⟨18, [16, 23, 11, 6], 2⟩,
    .sector ⟨22, [8, 20, 19, 10], 2⟩,
    .sector ⟨22, [8, 20, 19, 10], 3⟩,
    .sector ⟨22, [20, 19, 10, 8], 2⟩]
  tree := .box (.close 5 0x542151a8519854972194)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16412 : FaceCase 12 Order12.bounds tab12 where
  index := 16412
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,ceIg,cflh,cgd,dKF,dLe,eLI,gJK",12,0xa04000804000140084041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x39843,0x2da53,0x35e53,0x215b31c66,0x2576ae066,0x1edbd2276,0x22a65a676,0xa5e484,0x546884,0xac1694,0x9daa94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨16, [6, 21, 11], 2⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 2 0x90755093)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16421 : FaceCase 12 Order12.bounds tab12 where
  index := 16421
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,ceg,cfkI,cld,dlG,dke,ejLg,hKi",12,0x850001044000140204001410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x75ab33c5848,0x2da53,0x6c0d2a5de58,0x859c64,0x7de274,0x52483,0x532884,0xab5694,0x4ea93,0x8de8c4,0xada0d4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨16, [6, 22, 13], 2⟩,
    .sector ⟨18, [6, 20, 8], 1⟩,
    .sector ⟨20, [18, 23, 12, 8], 2⟩,
    .sector ⟨22, [14, 21, 16], 1⟩]
  tree := .box (.close 2 0xa7637690)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
