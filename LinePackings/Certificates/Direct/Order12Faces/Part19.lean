module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case23888 : FaceCase 12 Order12.bounds tab12 where
  index := 23888
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfJKh,cgKi,dhK,dLG,eGHI,eJf",12,0x201400a84002040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x559024,0xf3655236,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x2574d6066,0x23445a676,0x64eca4,0xbc9ab4,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨16, [6, 14, 21], 2⟩,
    .sector ⟨22, [8, 19, 10], 1⟩]
  tree := .box (.close 1 0xa493)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23905 : FaceCase 12 Order12.bounds tab12 where
  index := 23905
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfK,cKi,dhKj,diKL,eGHIJ,eJf",12,0x201402a84010040404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451abbc8c28,0x559024,0x3ceca655238,0x4dd634,0x31443,0x755844,0x2da53,0x6d1e54,0x4a063,0x46673,0xb4e884,0xacae94,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 4⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 3⟩]
  tree := .box (.close 2 0x91609140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23906 : FaceCase 12 Order12.bounds tab12 where
  index := 23906
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfKh,cgKi,dhK,dKL,eGHIJ,eJf",12,0x201402a84000040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451abbc8c28,0x559024,0x3ceca655238,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x956064,0x8d2674,0xb4e884,0xacae94,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 4⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 3⟩]
  tree := .box (.close 2 0x91609140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23907 : FaceCase 12 Order12.bounds tab12 where
  index := 23907
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfKh,cgKi,dhKj,diKL,eGHIJ,eJf",12,0x201402a84010040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451abbc8c28,0x559024,0x3ceca655238,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xb4e884,0xacae94,0x3aac3,0x51ed3,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 4⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 3⟩]
  tree := .box (.close 2 0x91609140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23908 : FaceCase 12 Order12.bounds tab12 where
  index := 23908
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfKh,cgKi,dhKj,diL,eGHI,eJf",12,0x201400a84010040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451abbc8c28,0x559024,0x3ceca655238,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0x169c6885,0x1584ae95,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 20, 22], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨12, [10, 21, 14, 4], 1⟩,
    .sector ⟨16, [6, 14, 21, 18], 1⟩,
    .sector ⟨16, [6, 14, 21, 18], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨20,13,15,17⟩]
  tree := .box (.close 9 0x53a885a7a58785a6a37553a2a5628561a531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23909 : FaceCase 12 Order12.bounds tab12 where
  index := 23909
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfKh,cgKi,dhj,diKL,eGHJ,eJf",12,0x201402284010040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451abbc8c28,0x559024,0x3ceca655238,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xb4e884,0xacae94,0x3aac3,0x51ed3,0x84aae4,0xa4e2f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨20, [8, 13, 15, 19], 3⟩,
    .sector ⟨20, [13, 15, 19, 8], 2⟩]
  tree := .box (.close 2 0x90419160)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23938 : FaceCase 12 Order12.bounds tab12 where
  index := 23938
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cflh,cgKi,dhKj,diKL,eHIJ,eJgf",12,0x205402a04010040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451edbc8c28,0x559024,0x3cecc755238,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xb4e884,0xacae94,0x32ca3,0x5dab3,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [12, 21, 16, 4], 2⟩,
    .sector ⟨20, [8, 15, 17, 19], 2⟩,
    .sector ⟨22, [8, 19, 12, 10], 2⟩]
  tree := .box (.close 1 0x8641)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24035 : FaceCase 12 Order12.bounds tab12 where
  index := 24035
  code := ⟨"12 bcd,adef,afgh,aijb,bklf,begc,cflh,cgKi,dhKj,diKL,eHIJ,eJg",12,0x204402a04010040404040410411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x451edbc8c28,0x29023,0x3cecc755238,0x25633,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xb4e884,0x532c84,0xbb5694,0xacae94,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 20, 22, 10], 2⟩,
    .sector ⟨10, [2, 8, 12, 4], 2⟩,
    .sector ⟨14, [12, 21, 16, 4], 2⟩,
    .sector ⟨18, [16, 21, 23, 6], 2⟩]
  tree := .box (.close 1 0xb186)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24164 : FaceCase 12 Order12.bounds tab12 where
  index := 24164
  code := ⟨"12 bcd,adef,afgh,aijeb,bdG,bkc,cEl,cli,dhlj,dilK,fLJ,gKjih",12,0x954002010010040404000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x154bb5026,0x1d233,0x12cb55636,0x31279d1447,0x759844,0x2eb2321a57,0x6dde54,0x4a063,0x46673,0x42ce3,0x5e2f3,0x4ad03,0x5e713,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 2⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 3⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 4⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨22,18,16,14⟩]
  tree := .box (.close 6 0x609770966084806484608640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24165 : FaceCase 12 Order12.bounds tab12 where
  index := 24165
  code := ⟨"12 bcd,adef,afgh,aijeb,bdG,bkc,cElh,cgli,dhj,dilK,fLJ,gKjh",12,0x914002010010040404040408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x154bb5026,0x1d233,0x12cb55636,0x31279d1447,0x39843,0x2eb2321a57,0x35e53,0x4a063,0x46673,0x3acc3,0x5ded3,0x84ace4,0xbce2f4,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 6, 13], 2⟩,
    .sector ⟨14, [12, 22, 16, 4], 2⟩,
    .sector ⟨22, [12, 21, 18, 14], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 4 0x6210619860848640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24166 : FaceCase 12 Order12.bounds tab12 where
  index := 24166
  code := ⟨"12 bcd,adef,afgh,aijeb,bdG,bkc,cElh,cgli,dhlj,dilK,fLJ,gKjih",12,0x954002010010040404040408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x154bb5026,0x1d233,0x12cb55636,0x31279d1447,0x39843,0x2eb2321a57,0x35e53,0x4a063,0x46673,0x3acc3,0x5ded3,0x42ce3,0x5e2f3,0x4ad03,0x5e713,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨12, [9, 22, 14, 4], 2⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨22,18,16,14⟩,
    .fan ⟨22,16,14,12⟩]
  tree := .box (.close 4 0x9076709460848064)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24342 : FaceCase 12 Order12.bounds tab12 where
  index := 24342
  code := ⟨"12 bcd,adef,afgh,aijeb,bdjk,bgc,cfJKh,cgKl,dlj,diGe,eGHL,hKi",12,0x850000284012140004040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x53271bd1028,0x1d233,0x4d6d0935638,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x22463,0x4d273,0x46673,0xa36484,0x9b2a94,0x3aac3,0x51ed3,0x5aae3,0x52ef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨22, [21, 16, 14], 1⟩,
    .fan ⟨2,0,6,8⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨18,8,6,16⟩]
  tree := .box (.close 5 0xa094a984a0439043a062)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
