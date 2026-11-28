	.section .text.init
	.globl _start
_start:
	la sp, _stack_top
	call main
	la t0, done_flag
	li t1, 1
	sw t1, 0(t0)
1:	j 1b

/* Appel du code compilé par le compilateur prouvé de bedrock2 : il ne sauvegarde pas s0-s11 pour nous. */
	.text
	.globl bs_wrap
bs_wrap:
	addi sp, sp, -52
	sw ra, 0(sp)
	sw s0, 4(sp)
	sw s1, 8(sp)
	sw s2, 12(sp)
	sw s3, 16(sp)
	sw s4, 20(sp)
	sw s5, 24(sp)
	sw s6, 28(sp)
	sw s7, 32(sp)
	sw s8, 36(sp)
	sw s9, 40(sp)
	sw s10, 44(sp)
	sw s11, 48(sp)
	la t0, bedrock_blob
	li t1, BOOK_STEP_OFF
	add t0, t0, t1
	jalr ra, 0(t0)
	lw ra, 0(sp)
	lw s0, 4(sp)
	lw s1, 8(sp)
	lw s2, 12(sp)
	lw s3, 16(sp)
	lw s4, 20(sp)
	lw s5, 24(sp)
	lw s6, 28(sp)
	lw s7, 32(sp)
	lw s8, 36(sp)
	lw s9, 40(sp)
	lw s10, 44(sp)
	lw s11, 48(sp)
	addi sp, sp, 52
	ret

	.section .blob, "ax"
	.balign 4
	.globl bedrock_blob
bedrock_blob:
	.incbin "match.bin"
